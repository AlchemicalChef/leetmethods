import type { Problem } from '@/lib/problems/types';

import treeMirror from './tree-mirror.json';
import treeSizeNode from './tree-size-node.json';
import bstInsertMember from './bst-insert-member.json';
import treeLeafCount from './tree-leaf-count.json';
import swapInvolutive from './swap-involutive.json';

export const dataStructuresProblems: Problem[] = [
  treeMirror as Problem,
  treeSizeNode as Problem,
  bstInsertMember as Problem,
  treeLeafCount as Problem,
  swapInvolutive as Problem,
];
