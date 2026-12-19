from pathlib import Path
text=Path('fisher-axioms.log').read_text()
assert 'sorryAx' not in text
assert 'declaration uses' not in text
for line in text.splitlines():
    if 'depends on axioms:' in line:
        deps=line.split('depends on axioms:',1)[1]
        assert 'sorry' not in deps.lower()
print('FISHER_CORE_AUDIT=PASS')
