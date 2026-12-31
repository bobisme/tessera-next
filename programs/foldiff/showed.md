# What foldiff showed

Two fresh agents wrote it from the guide alone on 2026-12-30, as a part of a trial: [the request](task.md) is word by word what they got. Both programs were right for all 60 folders that a judge drew. This is the
one with properties of the comparison (`difference.tes`); one test of the whole program is taken from the other version. What got in their way:

1. **A file that is no text could not be read.** Both started `sha256sum`, with 200 files at a time, and read its answer, in 50 lines. So `Bytes`, `std.fs.chunks` and `std.hash.sha256` are built now (bn-3rx7).
   The 50 lines are three, the program needs no other one any more, `uses process` is gone, and its tests read files too.
2. **`Found⟨path, size: info.size⟩` was refused**, since nothing said that a size is never below 0. The library says so now.
3. **Limits inside a tuple get lost:** `Ok(flatten(found))` for `Array (String, I64[0..])`, when the items come from a function that calls itself. A record with a limited field is fine.

Two times 605 MB in 911 files take 0.9 s, with `sha256sum` it was 0.65. It holds 4 MB meanwhile.
The judge of the trial, which is not in this repository, then drew 400 pairs of folders, and a reviewer 500 with a judge of their own: all right.

Left open: one name in a folder that is no valid UTF-8 makes the whole folder unreadable, `cannot read old as a folder: InvalidText` (bn-230x), also with `--ignore`.
