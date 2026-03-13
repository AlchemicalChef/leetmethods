import type { Problem } from '@/lib/problems/types';

import evenDouble from './even-double.json';
import subDiag from './sub-diag.json';
import mulComm from './mul-comm.json';
import evenOddDec from './even-odd-dec.json';
import add1R from './add-1-r.json';

export const arithmeticProblems: Problem[] = [
  evenDouble as Problem,
  subDiag as Problem,
  mulComm as Problem,
  evenOddDec as Problem,
  add1R as Problem,
];
