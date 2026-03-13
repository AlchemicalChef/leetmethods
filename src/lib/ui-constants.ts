/**
 * UI constants for consistent styling and ordering across LeetMethods.
 *
 * Category constants (labels, colors, order) are derived from the central
 * category registry and re-exported here for convenience. Difficulty constants
 * are defined directly since they rarely change.
 *
 * @module ui-constants
 */

import type { Difficulty } from '@/lib/problems/types';
export {
  CATEGORY_LABELS,
  CATEGORY_COLORS,
  ALL_CATEGORY_IDS as CATEGORY_ORDER,
} from '@/lib/problems/category-registry';

/* ============================================================================
 * Difficulty Constants
 * ========================================================================= */

/** Tailwind CSS class strings for difficulty level badges. */
export const DIFFICULTY_COLORS: Record<Difficulty, string> = {
  easy: 'bg-green-100 text-green-800 dark:bg-green-900 dark:text-green-200',
  medium: 'bg-yellow-100 text-yellow-800 dark:bg-yellow-900 dark:text-yellow-200',
  hard: 'bg-red-100 text-red-800 dark:bg-red-900 dark:text-red-200',
};

/** Tailwind CSS class strings for learning path difficulty badges. */
export const PATH_DIFFICULTY_COLORS: Record<string, string> = {
  beginner: 'bg-green-100 text-green-800 dark:bg-green-900 dark:text-green-200',
  intermediate: 'bg-yellow-100 text-yellow-800 dark:bg-yellow-900 dark:text-yellow-200',
  advanced: 'bg-red-100 text-red-800 dark:bg-red-900 dark:text-red-200',
};

/** Numeric ordering for difficulty levels, used for sorting and comparison. */
export const DIFFICULTY_ORDER: Record<Difficulty, number> = { easy: 0, medium: 1, hard: 2 };
