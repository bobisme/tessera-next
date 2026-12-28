import os
def sub(f,*prs):
    s=open(f).read()
    for a,b in prs:
        assert a in s,(f,a)
        s=s.replace(a,b)
    open(f,'w').write(s)
sub('04_grades.tes',('Err(NotANumber) →','Err(_) →'))
sub('10_histogram.tes',('Err(TooLarge) → "too large"\n    Ok(xs)','Err(_) → "too large"\n    Ok(xs)'))
sub('14_primes.tes',('    NotANumber →','    _ →'))
sub('13_config.tes',('''  go(rows: Array (I64, String), i: I64, config: Config) → Result Config Problem ←
    if i = length(rows) then Ok(config) else go(rows, i + 1, setting(config, rows[i])?)
''',''),('parseConfig(text: String)','''go(rows: Array (I64, String), i: I64, config: Config) → Result Config Problem ←
  if i = length(rows) then Ok(config) else go(rows, i + 1, setting(config, rows[i])?)

parseConfig(text: String)'''))
sub('15_expr.tes',('(Num(0), x) | (x, Num(0)) → x','(Num(0), x) → x\n    (x, Num(0)) → x'),('(Num(1), x) | (x, Num(1)) → x','(Num(1), x) → x\n    (x, Num(1)) → x'))
sub('19_life.tes',('''((j, cell)) ↦
    match (cell, around(grid, i, j))
''','''((j, cell)) ↦ match (cell, around(grid, i, j))
'''))
sub('20_bowling.tes',('''  games ← map(enumerate(lines(input)), ((i, line)) ↦
    rolls ← tryMap(words(line), I64.parse)
    match rolls
''','''  games ← map(enumerate(lines(input)), ((i, line)) ↦ match tryMap(words(line), I64.parse)
'''))
sub('22_diff.tes',('''  go(i: I64, below: Array I64, out: Array (Array I64)) → Array (Array I64) ←
    if i < 0 then out
    else
      row ← rowFor(a[i], b, below, length(b) - 1, [0])
      go(i - 1, row, [row, ..out])
  go(length(a) - 1, last, [last])
''','''  rowsFrom(a, b, length(a) - 1, last, [last])

rowsFrom(a: Array String, b: Array String, i: I64, below: Array I64, out: Array (Array I64)) → Array (Array I64) ←
  if i < 0 then out
  else
    row ← rowFor(a[i], b, below, length(b) - 1, [0])
    rowsFrom(a, b, i - 1, row, [row, ..out])
'''),('Same(t) | Removed(t) → [..out, t]','Same(t) → [..out, t]\n      Removed(t) → [..out, t]'),('Same(t) | Added(t) → [..out, t]','Same(t) → [..out, t]\n      Added(t) → [..out, t]'))
sub('23_uniq.tes',('  longest ← fold(all, None,','  nothing: Option Run ← None\n  longest ← fold(all, nothing,'))
