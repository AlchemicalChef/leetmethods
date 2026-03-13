import type { Problem } from '@/lib/problems/types';

import modusPonens from './modus-ponens.json';
import doubleNegation from './double-negation.json';
import andComm from './and-commutative.json';
import orComm from './or-commutative.json';
import existsWitness from './exists-witness.json';
import falseImplies from './false-implies-anything.json';
import contrapositive from './contrapositive.json';
import iffSymmetric from './iff-symmetric.json';

export const logicProblems: Problem[] = [
  modusPonens as Problem,
  doubleNegation as Problem,
  andComm as Problem,
  orComm as Problem,
  existsWitness as Problem,
  falseImplies as Problem,
  contrapositive as Problem,
  iffSymmetric as Problem,
];
