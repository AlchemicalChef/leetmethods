import type { Problem } from '@/lib/problems/types';

import listLengthApp from './list-length-app.json';
import listRevRev from './list-rev-rev.json';
import listAppNil from './list-app-nil.json';
import listMapId from './list-map-id.json';
import listFilterLength from './list-filter-length.json';
import listAppAssoc from './list-app-assoc.json';
import listRevLength from './list-rev-length.json';

export const listsProblems: Problem[] = [
  listLengthApp as Problem,
  listRevRev as Problem,
  listAppNil as Problem,
  listMapId as Problem,
  listFilterLength as Problem,
  listAppAssoc as Problem,
  listRevLength as Problem,
];
