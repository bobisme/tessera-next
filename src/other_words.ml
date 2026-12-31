(* What Python, JavaScript, Rust and Go call it, and what to write here instead. None of these words means anything in Tessera: they only stand in messages of check, and in
   tessera show. test/parts/other_words.ml checks each answer and runs those that it can, with the values that the names have there.

   A line: the words | what the first argument is, or any | what to write | what is different, or nothing. Words count without _ and capitals. A word with /2 is one that the
   library has, but not with 2 arguments. *)
let list =
  {|
push append pushback | Array | [..xs, item] | a new array; xs stays as it is
append push writestring pushstr concat | String | f"{text}{other}" | a new text
extend concat appendall addall extendfromslice | Array | [..xs, ..ys] | a new array
unshift prepend pushfront | Array | [item, ..xs] | a new array
insert splice | Array | [..take(xs, i), item, ..drop(xs, i)] | a new array
pop popback | Array | (last(xs), dropLast(xs, 1)) | the item as an Option, and a new array without it
shift popfront | Array | (first(xs), drop(xs, 1)) | the item as an Option, and a new array without it
remove removeat delete | Array | [..take(xs, i), ..drop(xs, i + 1)] | a new array without the item at i; by its value: filter(xs, x ↦ x ≠ item)
len size | Array String Dict Set | length(xs) | of a String in characters, not in bytes
count | Array | length(filter(xs, x ↦ x = item)) | how many are equal to item; all of them: length(xs)
count | String | length(split(text, part)) - 1 | how often part stands there; all characters: length(text)
reduce foldl foldleft inject | Array | fold(xs, 0, (sum, x) ↦ sum + x) | it always has a start
foreach | Array | for x in xs | what it does stands in the lines below, further in
some | Array | any(xs, x ↦ x > 0) |
every | Array | all(xs, x ↦ x > 0) |
includes has | Array String Dict Set | contains(xs, item) | short: item ∈ xs
haskey containskey | Dict | contains(dict, key) |
sorted sortunstable toSorted | Array | sort(xs) | a new array
sortbykey sortedby | Array | sortBy(xs, x ↦ x) | a new array; the largest first: sortBy(xs, x ↦ descending(x))
reversed rev toReversed | Array | reverse(xs) | a new array
range xrange arange | any | 0..<n | an array of the numbers from 0, without n; in a loop: for i in 0..<n
head | Array | first(xs) | an Option
tail rest | Array | drop(xs, 1) | empty if xs is
init | Array | dropLast(xs, 1) | empty if xs is
at nth elementat | Array | get(xs, i) | an Option, from 0; xs[i] stops if there is no such item; from the end: last(xs)
get at nth charat elementat | String | get(toRunes(text), i) | an Option, from 0
first head | String | first(toRunes(text)) | an Option
last | String | last(toRunes(text)) | an Option
mean average avg | Array | sum(xs) ÷ length(xs) | an F64; stops if xs is empty
unique uniq dedup | Array | distinct(xs) | also if equal items do not stand side by side
flat | Array | flatten(parts) | one level
chunk chunked chunksof | Array | chunks(xs, n) |
window sliding | Array | windows(xs, n) |
counter tally valuecounts countby | Array | frequencies(xs) | a Dict
groupingby | Array | groupBy(xs, x ↦ x // 10) | a Dict
entries zipwithindex | Array | enumerate(xs) | pairs (index, item), from 0
position index findindexof | Array | indexOf(xs, item) | an Option, from 0; with a condition: findIndex(xs, x ↦ x > 0)
argmax | Array | map(maxBy(enumerate(xs), .1), .0) | an Option
argmin | Array | map(minBy(enumerate(xs), .1), .0) | an Option
fill full | any | Array.repeat(n, item) | the number first
repeat | String | join(Array.repeat(n, text), "") |
clone copy deepcopy collect toarray tolist list iter intoiter tovec | Array | xs | no value ever changes, so nobody needs a copy; map and filter give an array at once
sublist subarray | Array | slice(xs, start, end) | from 0, without the item at end; stops if there is no such place
slice/2 | Array | drop(xs, start) | empty behind the end; slice(xs, start, end) without the item at end
slice/2 | String | slice(text, start, length(text)) | stops if there is no such place
nonempty isnotempty | Array String Dict Set | ¬isEmpty(xs) |
substring sub | String | slice(text, start, end) | from 0, without the character at end; stops if there is no such place
substr | String | slice(text, start, end) | from 0, without the character at end, which is no length; stops if there is no such place
strip trimspace | String | trim(text) |
trimstart lstrip trimleft ltrim | String | String.from(dropWhile(toRunes(text), isSpace)) |
trimend rstrip trimright rtrim | String | String.from(reverse(dropWhile(reverse(toRunes(text)), isSpace))) |
trimprefix | String | removePrefix(text, part) | as it is if it does not begin so
trimsuffix | String | removeSuffix(text, part) | as it is if it does not end so
touppercase toupper uppercase | String | upper(text) |
tolowercase tolower lowercase casefold | String | lower(text) |
capitalize | String | f"{upper(String.from(take(toRunes(text), 1)))}{String.from(drop(toRunes(text), 1))}" | the others stay as they are
hasprefix beginswith startswith | String | startsWith(text, part) |
hassuffix endswith | String | endsWith(text, part) |
indexof find index | String | map(cut(text, part), ((before, _)) ↦ length(before)) | an Option, from 0, in characters
replaceall | String | replace(text, part, other) | every place
splitwhitespace fields | String | words(text) |
split/1 | String | words(text) | between blanks; for another separator: split(text, ",")
splitlines readlines | String | lines(text) |
splitonce splitn partition | String | cut(text, ",") | an Option of what stands in front and behind
chars runes characters tochararray list | String | toRunes(text) |
ord charcodeat codepointat | Rune | codePoint(rune) |
ord charcodeat codepointat | String | map(get(toRunes(text), i), codePoint) | an Option
chr fromcharcode | any | Rune.fromCodePoint(n) | an Option
isdigit isnumeric isdecimal | String | all(toRunes(text), isDigit) | true for ""
isalpha isletter isalphabetic | String | all(toRunes(text), isLetter) | true for ""
padleft rjust leftpad | String | padStart(text, n, ' ') |
zfill | String | padStart(text, n, '0') |
padright ljust rightpad | String | padEnd(text, n, ' ') |
join | String | join(pieces, text) | the pieces first, then what stands between them
join/1 | Array | join(pieces, "") |
str tostring string itoa repr stringify | any | f"{n}" | as a function: x ↦ f"{x}"
format sprintf | any | f"{text}: {formatFixed(ratio, 2)}" |
tofixed | F64 | formatFixed(ratio, 2) |
round/2 | F64 | formatFixed(ratio, 2) | a text; round(ratio) gives a whole number
parseint int atoi toint | any | I64.parse(text) | a Result; of an F64: truncate(ratio)
parsefloat float number tofloat | any | F64.parse(text) | a Result; of an I64: F64.from(n)
println echo puts printline consolelog console.log fmt.println log.println print | any | std.io.print(text)? | one text and the end of the line; numbers as f"{n}"
printf fmt.printf | any | std.io.print(f"{text}: {formatFixed(ratio, 2)}")? | with the end of the line
eprintln eprint console.error dbg | any | std.cli.exit(1, text) | as an Err of main it goes to stderr and ends the program with 1
panic throw raise fatal | any | impossible("the list is never empty") | only for what cannot happen, with the reason written out; all else is an Err
input readline scanln prompt std.io.readtext std.io.lines std.io.readline std.io.read sys.stdin.read sys.stdin.readlines io.stdin | any | lines(input) | input is the parameter of main(input: String) → String, all of stdin
getenv environ | any | std.env.get("HOME") | an Option
argv args | any | std.cli.args() | without the name of the program
readfile readtostring readtext open std.fs.read std.fs.open | any | std.fs.readText(path)? | the whole file, at most 8 MiB; line by line: std.fs.lines(path)
readbytes readat std.fs.bytes std.fs.chunk | any | std.fs.chunks(path, 65536) | a Stream of Bytes, from the beginning
std.fs.hash sha256 | any | std.hash.sha256(std.fs.chunks(path, 65536))? | 64 digits
writefile | any | std.fs.writeText(path, text)? | the whole file
appendfile | any | std.fs.append(path, text)? |
os.path.join path.join filepath.join | any | f"{path}/{text}" | a path is a String
exists pathexists fileexists | any | std.fs.info(path)? is Some(_) | in an if; info also says whether it is a folder
stat metadata | any | std.fs.info(path)? | an Option
isdir isfile | any | map(std.fs.info(path)?, .kind) | an Option of File, Folder, Link or Other
mkdir makedirs mkdirall createdirall | any | std.fs.createDir(path)? | with the folders above
unlink removefile deletefile std.fs.delete os.remove os.unlink fs.unlink | any | std.fs.remove(path)? |
rmtree removedirall os.removeall shutil.rmtree | any | std.fs.removeAll(path)? |
listdir readdir | any | std.fs.list(path)? | sorted names, without the folder in front
exec spawn system popen subprocess.run | any | std.process.run("git", ["status"])? | what it prints; another code than 0 is an Err
fetch urlopen http.get requests.get | any | std.http.get(std.http.site("https://example.org")?, "/")? | the text of the answer
dumps tojsonstring json.stringify json.dumps json.marshal | any | toJson(xs) |
loads json.parse json.loads json.unmarshal | any | (Array I64).fromJson(text) | a Result; the type in front says what to read, as in Config.fromJson(text)
math.random random.random random.float64 | any | std.random.uniformF64(key) | from 0 to below 1; key ← std.random.key(42), a new one for each number: std.random.derive(key, i)
choice random.choice | any | xs[std.random.uniformI64(key, 0..<length(xs))] | key ← std.random.key(42), a new one for each number: std.random.derive(key, i)
shuffle random.shuffle | any | map(sortBy(enumerate(xs), ((place, _)) ↦ std.random.uniformF64(std.random.derive(key, place))), .1) | a new array; key ← std.random.key(42)
randint randrange random random.randint random.randrange random.intn | any | std.random.uniformI64(key, 1..=6) | key ← std.random.key(42), a new one for each number: std.random.derive(key, i)
unwrap expect | Option Result | must(option) | stops without a value; to hand on an error write ? behind it
unwrapor valueor ordefault | Option Result | getOr(option, 0) |
get/3 getordefault | Dict | getOr(dict[key], 0) |
iserr | Result | ¬isOk(result) |
ok | Result | toOption(result) |
null nil undefined none | any | None | the type of what can be missing is Option
put set add setdefault store | Dict | insert(dict, key, value) | a new Dict; dict stays as it is
add | Set | insert(set, item) | a new Set; set stays as it is
add | Array | [..xs, item] | a new array; xs stays as it is
del delete pop | Dict | remove(dict, key) | a new Dict; the value: dict[key], an Option
delete discard pop | Set | remove(set, item) | a new Set
update assign | Dict | merge(dict, dict) | a new Dict; of equal keys the right one wins
items object.entries | Dict | entries(dict) | an array of (key, value)
hashmap map.new hashmap.new dict dict.new btreemap.new object.fromentries | any | Dict.from([("a", 1)]) | a Dict never changes: insert(dict, key, value) gives a new one
hashset set.new hashset.new | any | Set.from(xs) | a Set never changes: insert(set, item) gives a new one
vec.new array.new | any | [] | an array never changes: [..xs, item] gives a new one
array.from vec.from | any | xs | no value ever changes, so nobody needs a copy; map and filter give an array at once
errors.new fmt.errorf | any | Err(text) | a function that can fail gives a Result, best with a type of your own for its errors
take | String | String.from(take(toRunes(text), n)) |
drop skip | String | String.from(drop(toRunes(text), n)) |
skip | Array | drop(xs, n) |
reverse reversed rev | String | String.from(reverse(toRunes(text))) |
ceil | F64 | ceiling(ratio) | an I64
trunc | F64 | truncate(ratio) | an I64
log | any | ln(ratio) | the base is e; also log2(ratio) and log10(ratio)
mod rem | any | modulo(n, 10) | not below 0; with the sign of n: remainder(n, 10)
divmod | any | (n // 10, modulo(n, 10)) |
sign signum sgn | I64 F64 | compare(n, 0) | -1, 0 or 1
clamp | any | max(0, min(n, 10)) |
time.time date.now performance.now datetime.now | any | std.time.now() |
|}

type t = { words : string list; first : string list;  (** Array, String; none for any *) write : string; but : string }

(* toUpperCase, to_upper_case and ToUpperCase are one word. *)
let plain word = String.lowercase_ascii (String.concat "" (String.split_on_char '_' word))

let all =
  lazy
    (let part text = String.trim text in
     let one line =
       match String.split_on_char '|' line with
       | words :: first :: write :: but ->
           let first = match String.split_on_char ' ' (part first) with [ "any" ] -> [] | types -> types in
           Some { words = List.map plain (String.split_on_char ' ' (part words)); first; write = part write; but = part (String.concat "|" but) }
       | _ -> None
     in
     List.filter_map one (String.split_on_char '\n' list))

let by_word = lazy (let found = Hashtbl.create 500 in List.iter (fun one -> List.iter (fun word -> Hashtbl.add found word one) one.words) (List.rev (Lazy.force all)); found)
let whole word = Hashtbl.find_all (Lazy.force by_word) (plain word)

(* What a message or tessera show asks. *)
type asked = {
  word : string;  (** push, Array.push, std.fs.exists, console.log *)
  first : string;  (** the type of the first argument; "" if nobody knows it, ? if it has no name *)
  is_there : bool;  (** the library has the word, for other types *)
}

let ask ?(first = "") ?(is_there = false) word = { word; first; is_there }

(* In front of a name these mean another language, unless a program has something that is called so. *)
let is_module name =
  List.mem (plain name)
    [ "bufio"; "collections"; "console"; "date"; "errors"; "fmt"; "functools"; "ioutil"; "itertools"; "json"; "math"; "maths"; "number"; "object"; "os"; "os.path"; "slices"; "sort"; "strconv"; "string"; "strings"; "sys" ]

(* What a word behind such a module is for: strings.Count, Object.assign. Behind any other, as in os and json, only what needs no type counts: os.remove removes no item. *)
let first_behind front =
  match plain front with
  | "string" | "strings" -> "String"
  | "slices" | "sort" | "collections" | "functools" | "itertools" -> "Array"
  | "object" -> "Dict"
  | "math" | "maths" | "number" -> "F64"
  | _ -> "?"

let has text part =
  let n = String.length part in
  let rec go i = i + n <= String.length text && (String.sub text i n = part || go (i + 1)) in
  go 0

(* os.path.exists: what is in front of the last word. *)
let split word = match String.rindex_opt word '.' with Some i -> (String.sub word 0 i, String.sub word (i + 1) (String.length word - i - 1)) | None -> ("", word)

let find { word; first; is_there } =
  let front, last = split word in
  let front = if String.starts_with ~prefix:"std." front then String.sub front 4 (String.length front - 4) else front in
  let is_type = front <> "" && not (List.mem front Common.modules || is_module front) && Spelling.is_upper front.[0] in
  let first = if first <> "" then first else if is_type then front else if is_module front then first_behind front else "" in
  let found =
    match whole word with
    | _ :: _ as found -> found
    | [] when front = "" -> []
    (* Not std.regex.find, and no std.io.readText that reads a file. *)
    | [] when List.mem front Common.modules -> List.filter (fun one -> has one.write ("std." ^ front ^ ".")) (whole last)
    | [] when is_type || is_module front -> whole last
    | [] -> []
  in
  List.filter (fun (one : t) -> if one.first = [] then not is_there else first = "" || List.mem first one.first) found

let said one = if one.but = "" then one.write else Printf.sprintf "%s (%s)" one.write one.but
let for_words (one : t) = if one.first = [] then "" else "for " ^ String.concat ", " one.first

(* Behind a message: "; write [..xs, item] (a new array; xs stays as it is)", or "". *)
let hint asked =
  match find asked with
  | [] -> ""
  | [ one ] -> "; write " ^ said one
  | found -> "; write " ^ String.concat ", or " (List.map (fun one -> match for_words one with "" -> said one | words -> Printf.sprintf "%s: %s" words (said one)) found)
