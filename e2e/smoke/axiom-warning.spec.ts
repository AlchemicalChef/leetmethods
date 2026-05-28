import { test, expect } from '@playwright/test';
import { waitForCoqReady } from '../fixtures/test-fixtures';

const AXIOM_WARNING = /unproven axiom/i;

async function setEditor(page: import('@playwright/test').Page, code: string) {
  const editor = page.locator('.cm-content').first();
  await editor.click();
  await page.keyboard.press(process.platform === 'darwin' ? 'Meta+a' : 'Control+a');
  await page.keyboard.press('Backspace');
  await editor.pressSequentially(code);
}

test('axiom warning clears after removing Admitted and re-running', async ({ page }) => {
  await page.goto('/problems/double-negation');
  await waitForCoqReady(page);

  // 1. Run a proof body that ends in Admitted -> warning should appear.
  await setEditor(
    page,
    'Theorem double_negation_intro : forall P : Prop, P -> ~~P.\nProof.\nintros P HP HnP.\nAdmitted.'
  );
  await page.getByLabel('Execute all').first().click();
  await expect(page.getByText(AXIOM_WARNING).first()).toBeVisible({ timeout: 10000 });

  // 2. Replace with a complete proof (no Admitted) and re-run.
  await setEditor(
    page,
    'Theorem double_negation_intro : forall P : Prop, P -> ~~P.\nProof.\nintros P HP HnP.\napply HnP.\nexact HP.\nQed.'
  );
  await page.getByLabel('Execute all').first().click();
  await page.waitForTimeout(3000);

  // The stale warning must be gone.
  await expect(page.getByText(AXIOM_WARNING)).toHaveCount(0);
});
