# What is different between two folders?

I have a copy of a folder on another disk, and I want to know what is different before I copy over it.

    foldiff OLD NEW [--ignore NAME]...

prints, for example,

    ~ notes/plan.md (1204 → 1310 bytes)
    - notes/todo.md
    > photos/a.jpg → photos/2026/beach.jpg
    + readme.txt
    1 added, 1 removed, 1 changed, 1 moved, 48 the same

- It compares all files in the two folders and in the folders below, by their path in there. `+` is only in NEW, `-` only in OLD, `~` is in both with other contents. Not the time counts, but every byte. There are pictures
  among them, and none is larger than 5 MB.
- **Moved:** a file that is gone and one that is new with the same contents are one that was moved, and then it is neither removed nor added. If several fit, take the gone files in the order of their paths, and for each the first new one by path that
  is not taken yet. Empty files never count as moved.
- The lines are sorted by path, signs compared one by one as the computer does it; a moved file stands at its old path. The last line always comes, also with zeros.
- `--ignore NAME` can stand there several times: files and folders of this name count nowhere, neither do the contents of such a folder.
- Links are left alone, whatever they lead to, and so is everything that is no file. An empty folder does not count. If there is a file `x` in one and a folder `x` in the other, then the file is gone or new, and so are the files in the folder.
- It ends with code 0 if nothing is different and with 1 if something is. If OLD or NEW is no folder, if something cannot be read, or if the words of the command are wrong, it says so on stderr, prints nothing else and ends with code 2.

Write tests too.
