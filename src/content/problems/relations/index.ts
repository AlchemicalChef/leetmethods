import type { Problem } from '@/lib/problems/types';

import leRefl from './le-refl.json';
import leTrans from './le-trans.json';
import eqPair from './eq-pair.json';
import leAntisym from './le-antisym.json';
import eqSymTrans from './eq-sym-trans.json';
import eqSymmetry from './eq-symmetry.json';

export const relationsProblems: Problem[] = [
  leRefl as Problem,
  leTrans as Problem,
  eqPair as Problem,
  leAntisym as Problem,
  eqSymTrans as Problem,
  eqSymmetry as Problem,
];
