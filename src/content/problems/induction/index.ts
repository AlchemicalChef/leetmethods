import type { Problem } from '@/lib/problems/types';

import plusNZero from './plus-n-zero.json';
import plusComm from './plus-comm.json';
import multNZero from './mult-n-zero.json';
import plusAssoc from './plus-assoc.json';
import doublePlus from './double-plus.json';
import plusNSm from './plus-n-sm.json';
import mul1R from './mul-1-r.json';

export const inductionProblems: Problem[] = [
  plusNZero as Problem,
  plusComm as Problem,
  multNZero as Problem,
  plusAssoc as Problem,
  doublePlus as Problem,
  plusNSm as Problem,
  mul1R as Problem,
];
