# The functions below a line `# Never stops` or `# Its items never stop` of lib/prelude.tes, as two lists in OCaml.
/^# Never stops(\.| if .*\.)$/ { list = "functions" }
/^# Its items never stop\.$/ { list = "items" }
list != "" && !/^#/ { name = $0; sub(/^pub /, "", name); sub(/\(.*/, "", name); names[list] = names[list] " \"" name "\";"; list = "" }
END { print "let functions = [" names["functions"] " ]"; print "let items = [" names["items"] " ]" }
