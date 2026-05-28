import { describe, expect, it } from 'vitest';
import React from 'react';
import { renderToStaticMarkup } from 'react-dom/server';
import { FormattedDescription } from './format-text';

function render(text: string): string {
  return renderToStaticMarkup(React.createElement(FormattedDescription, { text }));
}

describe('FormattedDescription', () => {
  it('renders headings and paragraphs with inline formatting', () => {
    const html = render('# Title\n\nUse **bold**, *italic*, and `code`.');

    expect(html).toContain('<h1');
    expect(html).toContain('Title</h1>');
    expect(html).toContain('<strong>bold</strong>');
    expect(html).toContain('<em>italic</em>');
    expect(html).toContain('<code');
    expect(html).toContain('code</code>');
  });

  it('renders fenced code blocks with language classes', () => {
    const html = render('```coq\nTheorem demo : True.\n```');

    expect(html).toContain('<pre');
    expect(html).toContain('language-coq');
    expect(html).toContain('Theorem demo : True.');
  });

  it('renders an unclosed code block instead of dropping its contents', () => {
    const html = render('```coq\nProof.\n  exact I.');

    expect(html).toContain('<pre');
    expect(html).toContain('Proof.\n  exact I.');
  });

  it('treats unmatched formatting markers as literal text', () => {
    const html = render('A stray * marker and a `backtick stay visible.');

    expect(html).toContain('<span>*</span>');
    expect(html).toContain('<span>`</span>');
    expect(html).toContain('backtick stay visible.');
  });
});
