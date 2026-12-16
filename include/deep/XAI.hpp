#ifndef XAI2__HPP__
#define XAI2__HPP__

#include "RndLearnerV4.hpp"
#include "BackwardRewriter.hpp"
#include <cmath>
#include <fstream>
#include <functional>
#include <random>

// use EGG?
// possibility

using namespace std;
using namespace boost;
namespace ufo
{
  Expr property_to_propagate;
  int number_of_layers;
  bool QE2 = false;
  Expr my_if_condition;
  bool SKIP_CHECKS = true;

  // explanation mode: backpropagate a clause x_i >= c (or x_i <= c) instead of
  // the classification property; unset fields are drawn at random from EXPL_SEED
  bool EXPL_MODE = false;
  int EXPL_VAR = -1;            // output neuron i; -1: random among those in the query
  string EXPL_OP = "";          // "ge" or "le"; "": random
  string EXPL_CONST = "";       // decimal constant c; "": random in [EXPL_LO, EXPL_HI]
  double EXPL_LO = -1.0, EXPL_HI = 1.0;
  unsigned EXPL_SEED = 0;
  bool EXPL_WITH_PROP = false;  // backpropagate (classification property /\ clause)
  string DUMP_LEMMA0 = "";      // file to dump the backpropagated formula at counter = 0
  bool MBP_MODE = false;        // model-based projection: each ReLU takes the propagated sample's branch 


  class Xai : public RndLearnerV4
  {
    public:
      Xai (ExprFactory &_e, EZ3 &_z3, CHCs& _r, unsigned _to, int _debug) :
        RndLearnerV4 (_e, _z3, _r, _to, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, _debug)
          {} // GF: to clean


    void addToCandidates(int ind, Expr e, int debugMarker)
    {
      prof::Timer timer("addToCandidates");
      Expr rel = decls[ind];
      if (!hasOnlyVars(e, ruleManager.invVars[rel])) return;

      if (!containsOp<FAPP>(e)) return;

      e = simplifyBool(simplifyArithm(e));
      if (find(candidates[ind].begin(), candidates[ind].end(), e) !=
               candidates[ind].end()) return;

      if (isOpX<EQ>(e)) // symmetric case
      {
        if (find(candidates[ind].begin(), candidates[ind].end(),
            mk<EQ>(e->right(), e->left())) !=
                 candidates[ind].end()) return;
      }

      Expr lms = conjoin(sfs[ind].back().learnedExprs, m_efac);
      tribool implied;
      {
        prof::Timer timer("addToCandidates: implies (SMT)");
        implied = u.implies(lms, e);
      }
      if (implied) return;

      candidates[ind].push_back(e);

      if (printLog >= 2)
      {
        outs () << "adding to candidates: " << rel << " / "
                << debugMarker << ": ";
                pprint(e);
      }
    }

    Expr origTransBody;

    // decimal string (e.g. "-0.25") to an exact rational
    Expr mkDecimal(string s)
    {
      bool neg = !s.empty() && s[0] == '-';
      if (neg || (!s.empty() && s[0] == '+')) s = s.substr(1);
      size_t dot = s.find('.');
      string frac = (dot == string::npos) ? "" : s.substr(dot + 1);
      string digits = s.substr(0, dot) + frac;
      mpz_class den;
      mpz_ui_pow_ui(den.get_mpz_t(), 10, frac.size());
      mpq_class v(mpz_class(digits.empty() ? "0" : digits, 10), den);   // base 10: no octal for "0..."
      v.canonicalize();
      return mkTerm(mpq_class(neg ? -v : v), m_efac);
    }

    Expr explanationProperty(Expr classProp, ExprVector& y)
    {
      mt19937 gen(EXPL_SEED);

      // candidate neurons: the outputs the classification property talks about
      int i = EXPL_VAR;
      if (i < 0)
      {
        vector<int> cands;
        for (int k = 1; k < y.size(); k++)
          if (contains(classProp, y[k])) cands.push_back(k - 1);
        if (cands.empty()) cands.push_back(0);
        i = cands[uniform_int_distribution<int>(0, cands.size() - 1)(gen)];
      }
      if (i + 1 >= y.size())
      {
        outs() << "error: neuron x" << i << " does not exist\n";
        exit(1);
      }

      string op = EXPL_OP;
      if (op.empty()) op = uniform_int_distribution<int>(0, 1)(gen) ? "ge" : "le";
      if (op != "ge" && op != "le")
      {
        outs() << "error: unknown comparison " << op << " (use ge or le)\n";
        exit(1);
      }

      string cst = EXPL_CONST;
      if (cst.empty())
      {
        double r = uniform_real_distribution<double>(EXPL_LO, EXPL_HI)(gen);
        cst = to_string(round(r * 1000) / 1000);
      }

      Expr x = y[i + 1], c = mkDecimal(cst);
      Expr clause = (op == "ge") ? mk<GEQ>(x, c) : mk<LEQ>(x, c);
      outs() << "explanation clause: x" << i << (op == "ge" ? " >= " : " <= ") << cst << "\n";
      return EXPL_WITH_PROP ? mk<AND>(classProp, clause) : clause;
    }

    // dump e as a straight-line program, one DAG node per line:
    //   <id> var <k>      (the k-th argument of the invariant; 0 is the counter)
    //   <id> num <p/q>
    //   <id> <op> <ids>   (op in + * - neg ite >= <= > < = != and or not true false)
    void dumpFormula(Expr e, ExprVector& vars, string file)
    {
      ofstream out(file);
      map<Expr, int> ids;
      function<int(Expr)> rec = [&](Expr n) -> int
      {
        auto it = ids.find(n);
        if (it != ids.end()) return it->second;

        string line;
        if (isOpX<MPQ>(n)) line = "num " + getTerm<mpq_class>(n).get_str();
        else if (isOpX<MPZ>(n)) line = "num " + getTerm<mpz_class>(n).get_str();
        else if (isOpX<TRUE>(n)) line = "true";
        else if (isOpX<FALSE>(n)) line = "false";
        else if (bind::IsConst()(n))
        {
          int k = getVarIndex(n, vars);
          if (k < 0)
          {
            outs() << "error: formula mentions " << n << ", not a variable of the invariant\n";
            exit(1);
          }
          line = "var " + to_string(k);
        }
        else
        {
          string op;
          if (isOpX<PLUS>(n)) op = "+";
          else if (isOpX<MULT>(n)) op = "*";
          else if (isOpX<MINUS>(n)) op = "-";
          else if (isOpX<UN_MINUS>(n)) op = "neg";
          else if (isOpX<ITE>(n)) op = "ite";
          else if (isOpX<GEQ>(n)) op = ">=";
          else if (isOpX<LEQ>(n)) op = "<=";
          else if (isOpX<GT>(n)) op = ">";
          else if (isOpX<LT>(n)) op = "<";
          else if (isOpX<EQ>(n)) op = "=";
          else if (isOpX<NEQ>(n)) op = "!=";
          else if (isOpX<AND>(n)) op = "and";
          else if (isOpX<OR>(n)) op = "or";
          else if (isOpX<NEG>(n)) op = "not";
          else
          {
            outs() << "error: cannot dump operator of " << n << "\n";
            exit(1);
          }
          line = op;
          for (auto a = n->args_begin(); a != n->args_end(); ++a)
            line += " " + to_string(rec(*a));
        }
        int id = ids.size();
        ids[n] = id;
        out << id << " " << line << "\n";
        return id;
      };
      rec(e);
      outs() << "formula at counter = 0 dumped to " << file
             << " (" << ids.size() << " nodes)\n";
    }

    // the input point of the fact: its x_i = c (and x_i = x_j) conjuncts, otherwise any model of the fact;
    // it covers every variable but the counter (e.g., the MNIST inputs x50.. are not neurons)
    bool sampleFromFact(ExprSet& fct, ExprVector& vars, ExprSet neurons, ExprMap& sample)
    {
      ExprSet inputs(vars.begin() + 1, vars.end());
      auto covers = [&]() {
        for (auto & n : neurons) if (!sample.count(n)) return false;
        return true;
      };

      // simpEquivClasses may leave x_i = counter in the fact: the counter takes part in the chains
      ExprSet known(vars.begin(), vars.end());
      for (bool changed = true; changed; )
      {
        changed = false;
        for (auto f : fct)
        {
          if (!isOpX<EQ>(f)) continue;
          Expr v = f->left(), w = f->right();
          if (sample.count(v) || isNumericConst(v)) std::swap(v, w);
          Expr val = sample.count(w) ? sample[w] : w;
          if (known.count(v) && !sample.count(v) && isNumericConst(val))
          {
            sample[v] = val;
            changed = true;
          }
        }
      }
      sample.erase(vars[0]);
      if (covers()) return true;

      prof::Timer timer("processFact: sample from an SMT model of the fact");
      sample.clear();
      if (!u.isSat(fct)) return false;
      ExprMap model;
      u.getModel(inputs, model);
      for (auto & [v, val] : model)
        if (isNumericConst(val)) sample[v] = val;
      return covers();
    }

    void processFact(HornRuleExt& c)
    {
      int ind = getVarIndex(c.dstRelation, decls);
      ExprSet fct;
      Expr fact = replaceAll(c.body, c.dstVars, ruleManager.invVars[c.dstRelation]);
      getConj(fact, fct);

      // candidates first: their implication check then does not conjoin the (many) frozen lemmas
      ExprVector frozenLemmas;
      for (auto f : fct)
      {
        if (!isOpX<EQ>(f)) continue;
        bool frozen;
        {
          prof::Timer timer("processFact: isFrozenConstSelect");
          frozen = SKIP_CHECKS && BackwardRewriter::isFrozenConstSelect(ruleManager, c.dstRelation, f);
        }
        if (frozen) frozenLemmas.push_back(f);
        else addToCandidates(ind, f, 48);
      }
      for (auto f : frozenLemmas)
      {
        prof::Timer timer("processFact: addLemma (frozen)");
        addLemma(ind, sfs[ind].back(), f);
      }

      srand(clock());

      unique_ptr<prof::Timer> ctorTimer(new prof::Timer("processFact: BackwardRewriter constructor"));
      BackwardRewriter rewriter(m_efac, ruleManager, c,
        origTransBody ? origTransBody : ruleManager.chcs[1].body, printLog);
      ctorTimer.reset();
      ExprVector& y = ruleManager.invVars[c.dstRelation];

      number_of_layers = rewriter.numberOfLayers();
      if (MBP_MODE)
      {
        prof::Timer timer("processFact: forward propagation of the sample");
        ExprMap sample;
        if (!sampleFromFact(fct, y, rewriter.neurons(), sample))
        {
          outs() << "error: --mbp could not read an input point from the fact\n";
          exit(0);
        }
        rewriter.setSample(sample, number_of_layers);
      }
      Expr property = rewriter.classificationProperty();
      if (EXPL_MODE) property = explanationProperty(property, y);

      addToCandidates(ind, mk<GEQ>(y[0], mkMPZ(0, m_efac)), 0);
      addToCandidates(ind, mk<LEQ>(y[0], mkMPZ(number_of_layers, m_efac)), 100);

      for (int i = number_of_layers; i >= 0; --i)
      {
        Expr lemma = mk<OR>(mk<NEG>(mk<EQ>(y[0], mkMPZ(i, m_efac))), property);

        if (SKIP_CHECKS)
        {
          prof::Timer timer("processFact: addLemma (layer)");
          addLemma(ind, sfs[ind].back(), lemma);
        }
        else
          addToCandidates(ind, lemma, 1);

        if (i == 0 && !DUMP_LEMMA0.empty())
          dumpFormula(property, y, DUMP_LEMMA0);

        if (i == 0 && SKIP_CHECKS)
          exit(0);

        {
          prof::Timer timer("processFact: preimage, layer " + to_string(i - 1));
          property = rewriter.preimage(property, i - 1);
        }
        prof::count("preimage: dag size of result, layer " + to_string(i - 1), dagSize(property));
        if (MBP_MODE && !rewriter.holdsOnSample(property, i - 1))
          outs() << "warning: the sample violates the backpropagated property at layer " << i - 1 << "\n";
      }
    }

    ExprSet iters;

   
    void processTrans(HornRuleExt& c)
    {

      if (QE2)
      {
          Expr property = c.body;
          Expr* LHS = new Expr[property->arity()];
          Expr* RHS = new Expr[property->arity()];
          int size_of_lhs = 0;
          int size_of_rhs = 0;
          
          for (int i=0; i<property->arity(); ++i)
          {
            if (property->arg(i)->left()->arity()==1)
            {
              LHS[i] = property->arg(i)->left();
              size_of_lhs++;
              RHS[i] = property->arg(i)->right();
              size_of_rhs++;

              outs() << LHS[i] << endl;
              outs() << RHS[i] << endl;
            }
          }

     
          property_to_propagate = property_to_propagate->left()->left();

          for (int i=number_of_layers-1; i>=0; --i)
          {
              for (int j=0; j<property_to_propagate->arity(); ++j)
                for (int k=0; k<size_of_lhs; ++k)
                {
                    if (lexical_cast<string>(property_to_propagate->arg(j)->left())==lexical_cast<string>(BackwardRewriter::unprime(LHS[k],m_efac)))
                    {
                   
                    }

                    if (lexical_cast<string>(property_to_propagate->arg(j)->right())==lexical_cast<string>(BackwardRewriter::unprime(LHS[k],m_efac)))
                    {
                      
                    }
                }

              my_if_condition = mk<EQ>(my_if_condition->left(),mkMPZ(i,m_efac));
              Expr last_layer_candidate = mk<OR>(mk<NEG>(my_if_condition),property_to_propagate);
              int ind2 = getVarIndex(c.srcRelation, decls);
              addToCandidates(ind2,last_layer_candidate,55);
            }
        


      
       
          
      }

      int indSrc = getVarIndex(c.srcRelation, decls);
      int indDst = getVarIndex(c.dstRelation, decls);

      ExprSet coeffs;
      map <Expr, ExprSet> values;
      Expr itbl = NULL, itbu = NULL;

      for (auto & lm : sfs[indSrc].back().learnedExprs)
      {
        if (isOpX<EQ>(lm))
        {
          Expr var = NULL;
          Expr val = NULL;
          if (isNumericConst(lm->left()))
          {
            val = lm->left();
            var = lm->right();
          }
          if (isNumericConst(lm->right()))
          {
            val = lm->right();
            var = lm->left();
          }
          if (val == NULL) continue;

          if (isOpX<SELECT>(var) && isOpX<SELECT>(var->left()))
          {
            coeffs.insert(var->left());
            values[var->left()].insert(val);
            iters.insert(var->right());
          }
        }
        if (isOpX<LEQ>(lm))
        {
          if (lm->left() == c.srcVars[0]) itbu = lm->right();
        }
        if (isOpX<GEQ>(lm))
        {
          if (lm->left() == c.srcVars[0]) itbl = lm->right();
        }
      }

      if (!iters.empty())
      {
        ExprVector its;
        its.insert(its.end(), iters.begin(), iters.end());
        std::sort(its.begin(), its.end(), [](Expr& x, Expr& y) {return x < y;});
        addToCandidates(indSrc, mk<GEQ>(c.srcVars[0], its.front()), 1);
        addToCandidates(indSrc, mk<LEQ>(c.srcVars[0],
          mk<PLUS>(mkMPZ(1, m_efac), its.back())), 2);
      }

      if (itbl != NULL && itbu != NULL)
      {
        int sz = dagSize(c.body);
        ExprMap repl;
        for (auto & a : values)
          if (a.second.size() == 1)
            repl[mk<SELECT>(a.first, c.srcVars[0])] = *a.second.begin();
          c.body = replaceAll(c.body, repl);
          c.body = simplifyArithm(c.body);

        if (printLog >= 2)
          outs () << "simplified: " << sz << " -> " << dagSize(c.body) << "\n";
      }
    }

  
    void processQuery(HornRuleExt& c)
    {
      if (QE2)
      {
        Expr property = c.body;
        property_to_propagate = property->right(); 
        property_to_propagate = mk<NEG>(property_to_propagate);
        number_of_layers = lexical_cast<int>(property->left()->right());
        my_if_condition = mk<EQ>(property->left()->left(),mkMPZ(number_of_layers,m_efac));
        Expr last_layer_candidate = mk<OR>(mk<NEG>(my_if_condition),property_to_propagate);
        int ind2 = getVarIndex(c.srcRelation, decls);
        addToCandidates(ind2,last_layer_candidate,55);
      }


      ExprVector& v0 = ruleManager.invVars[c.srcRelation];
      int ind = getVarIndex(c.srcRelation, decls);

    }

   
    bool transSplit = false;
    void splitTransByLayer(HornRuleExt& c)
    {
      if (transSplit) return;
      int indSrc = getVarIndex(c.srcRelation, decls);
      Expr cnt = c.srcVars[0];

   
      map<Expr, ExprMap> perLayer;
      for (auto & lm : sfs[indSrc].back().learnedExprs)
      {
        if (!isOpX<EQ>(lm)) continue;
        Expr sel = lm->left(), val = lm->right();
        if (isNumericConst(sel)) std::swap(sel, val);
        if (!isOpX<SELECT>(sel) || !isNumericConst(val)) continue;
        Expr lv = sel->right();                      
        if (!isNumericConst(lv)) continue;
        perLayer[lv][mk<SELECT>(sel->left(), cnt)] = val;
      }
      if (perLayer.empty()) return;                   

      ExprVector cases;
      for (auto & a : perLayer)
      {
        Expr bl = replaceAll(c.body, a.second);       
        ExprMap cntRepl;
        cntRepl[cnt] = a.first;
        bl = replaceAll(bl, cntRepl);                
        bl = simplifyBool(simplifyArithm(bl));
        cases.push_back(mk<AND>(mk<EQ>(cnt, a.first), bl));
      }
      origTransBody = c.body;
      c.body = disjoin(cases, m_efac);
      transSplit = true;
    }

    tribool invSyn(int b = 0)
    {

     
      if (b == 2 /* 200 */ /* Change this and report runtimes */) return indeterminate;
      outs () << "\nINV SYN ROUND " << b << "\n";
      outs().flush();
      candidates.clear();


      for(int chc = ruleManager.chcs.size()-1; chc >= 0; chc--)
      {
        auto & c = ruleManager.chcs[chc];
      
        
        string kind = c.isFact ? "fact" : c.isInductive ? "trans" : "query";
        if (b == 0) 
        {
          prof::Timer timer("invSyn: simpEquivClasses (" + kind + ")");
          ExprSet bdy;
          getConj(c.body, bdy);
          ExprVector vars = c.srcVars;
          vars.insert(vars.end(), c.dstVars.begin(), c.dstVars.end());
         // outs() << "MY_PRINT" << endl << endl;
         // outs () << bdy << endl << endl;
          c.body = simpEquivClasses(vars, bdy, m_efac); // just drop it entirely: it is not needed
         // outs() << c.body << endl << endl;
         // exit(0);
        }
      
        prof::Timer timer("invSyn: process" + kind);
        if (c.isFact) processFact(c); 
        if (c.isInductive) processTrans(c);
        if (!c.isFact && ! c.isInductive) processQuery(c); 
      }

      for (auto & c : ruleManager.chcs)
        if (c.isInductive)
        {
          prof::Timer timer("invSyn: splitTransByLayer");
          splitTransByLayer(c);
        }

      bool res;
      {
        prof::Timer timer("invSyn: multiHoudini");
        res = multiHoudini(ruleManager.wtoCHCs);
      }
      if (res) assignPrioritiesForLearned();
      bool allChecked = false;
      if (res)
      {
        prof::Timer timer("invSyn: checkAllLemmas");
        allChecked = checkAllLemmas();
      }
      if (res)
      {
        if (allChecked)
        {
         
          return true;
        }
      }
      return invSyn(b + 1);
    }
  };

  inline void learnInvariants5(string smt, unsigned to, int debug, bool quantifier_elimination) // GF: to clean
  {
    ExprFactory m_efac;
    EZ3 z3(m_efac);
    CHCs ruleManager(m_efac, z3, debug - 2);   
    unique_ptr<prof::Timer> timer(new prof::Timer("learnInvariants5: parse"));
    auto res = ruleManager.parse(smt, 0, 0 /*doArithm*/);
    if (!res) return;
    timer.reset(new prof::Timer("learnInvariants5: initialize"));
    Xai ds(m_efac, z3, ruleManager, to, debug);
    for (auto dcl : ruleManager.decls) ds.initializeDecl(dcl->left());
    timer.reset();

    if (ds.invSyn())
    {
      ds.printSolution(false);
      errs() << "sat\n";
    }
    else
      errs() << "unknown\n";
  }
}

#endif

