#include "deep/XAI.hpp"

using namespace ufo;
using namespace std;

bool getBoolValue(const char * opt, bool defValue, int argc, char ** argv)
{
  for (int i = 1; i < argc; i++)
  {
    if (strcmp(argv[i], opt) == 0) return true;
  }
  return defValue;
}

char * getStrValue(const char * opt, char * defValue, int argc, char ** argv)
{
  for (int i = 1; i < argc-1; i++)
  {
    if (strcmp(argv[i], opt) == 0)
    {
      return argv[i+1];
    }
  }
  return defValue;
}

int getIntValue(const char * opt, int defValue, int argc, char ** argv)
{
  for (int i = 1; i < argc-1; i++)
  {
    if (strcmp(argv[i], opt) == 0)
    {
      char* p;
      int num = strtol(argv[i+1], &p, 10);
      if (*p) return 1;      // if used w/o arg, return boolean
      else return num;
    }
  }
  return defValue;
}

void getStrValues(const char * opt, vector<string> & values, int argc, char ** argv)
{
  for (int i = 1; i < argc-1; i++)
  {
    if (strcmp(argv[i], opt) == 0)
    {
      values.push_back(string(argv[i+1]));
    }
  }
}

int main (int argc, char ** argv)
{
  const char *OPT_HELP = "--help";
  const char *OPT_TO = "--to";
  const char *OPT_DEBUG = "--debug";
  const char *OPT_PROFILE = "--profile";
  const char *OPT_EXPL = "--expl";
  const char *OPT_EXPL_VAR = "--expl-var";
  const char *OPT_EXPL_OP = "--expl-op";
  const char *OPT_EXPL_CONST = "--expl-const";
  const char *OPT_EXPL_RANGE = "--expl-range";
  const char *OPT_EXPL_SEED = "--expl-seed";
  const char *OPT_EXPL_WITH_PROP = "--expl-with-prop";
  const char *OPT_DUMP_LEMMA0 = "--dump-lemma0";
  const char *OPT_MBP = "--mbp";

  if (getBoolValue(OPT_HELP, false, argc, argv) || argc == 1){
    outs () <<
        "* * *                                 XAIHorn v.0.0 - Copyright (C) 2025                                 * * *\n" <<
        "Usage:                          Purpose:\n" <<
        " xaihorn [--help]               show help\n" <<
        " freqhorn [options] <file.smt2>  discover invariants for a system of constrained Horn clauses\n\n" <<
        "Options:\n" <<
        " " << OPT_TO << "                            timeout for each Z3 run in ms (default: 1000)\n" <<
        " " << OPT_DEBUG << " <LVL>                   print debugging information during run (default level: 0)\n" <<
        " " << OPT_PROFILE << "                       print call counts and timings to stderr on exit\n\n" <<
        "Explanation mode (backpropagate a clause x_i >= c or x_i <= c instead of the classification property):\n" <<
        " " << OPT_EXPL << "                          enable it; unset parameters below are drawn at random\n" <<
        " " << OPT_EXPL_VAR << " <i>                  output neuron x_i (default: random among those in the query)\n" <<
        " " << OPT_EXPL_OP << " <ge|le>               comparison (default: random)\n" <<
        " " << OPT_EXPL_CONST << " <c>                decimal constant (default: random in the range below)\n" <<
        " " << OPT_EXPL_RANGE << " <lo> <hi>          range of the random constant (default: -1 1)\n" <<
        " " << OPT_EXPL_SEED << " <n>                 random seed (default: 0)\n" <<
        " " << OPT_EXPL_WITH_PROP << "                backpropagate (classification property /\\ clause)\n" <<
        " " << OPT_DUMP_LEMMA0 << " <file>           dump the formula at counter = 0 (input for experiments/plot_lemma0.py)\n" <<
        " " << OPT_MBP << "                           model-based projection: rewrite only the ReLU branches taken by the input point\n";

    return 0;
  }

  int to = getIntValue(OPT_TO, 1000, argc, argv);
  int debug = getIntValue(OPT_DEBUG, 0, argc, argv);
  prof::init(getBoolValue(OPT_PROFILE, false, argc, argv));

  EXPL_MODE = getBoolValue(OPT_EXPL, false, argc, argv);
  EXPL_VAR = getIntValue(OPT_EXPL_VAR, -1, argc, argv);
  EXPL_OP = getStrValue(OPT_EXPL_OP, (char *)"", argc, argv);
  EXPL_CONST = getStrValue(OPT_EXPL_CONST, (char *)"", argc, argv);
  EXPL_SEED = getIntValue(OPT_EXPL_SEED, 0, argc, argv);
  EXPL_WITH_PROP = getBoolValue(OPT_EXPL_WITH_PROP, false, argc, argv);
  DUMP_LEMMA0 = getStrValue(OPT_DUMP_LEMMA0, (char *)"", argc, argv);
  MBP_MODE = getBoolValue(OPT_MBP, false, argc, argv);
  for (int i = 1; i < argc - 2; i++)
    if (strcmp(argv[i], OPT_EXPL_RANGE) == 0)
    {
      EXPL_LO = atof(argv[i+1]);
      EXPL_HI = atof(argv[i+2]);
    }

  learnInvariants5(string(argv[argc-1]), to, debug, false);
  return 0;
}
