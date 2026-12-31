/* For planted_trial.sh, by the name that it is started with: systemd-run, systemctl, df, rustc, and python3 for room.py, as far as programs/planted needs them. As scripts these 200 starts were 0.4 G instructions. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

int main(int count, char **words) {
  const char *name = strrchr(words[0], '/'), *home = getenv("HOME");
  char path[4096];
  name = name ? name + 1 : words[0];
  if (!home) return 1;
  if (!strcmp(name, "systemd-run")) {
    /* Everything behind the options. */
    int i = 1;
    while (i < count && strcmp(words[i], "sh") && strcmp(words[i], "true")) i++;
    if (i < count) execvp(words[i], words + i);
    return 127;
  }
  if (!strcmp(name, "systemctl")) {
    /* Everything is in one group, and its count stands in $HOME/group. */
    snprintf(path, sizeof path, "%s/group", home);
    for (int i = 1; i < count; i++)
      if (!strcmp(words[i], "show") && !access(path, F_OK)) printf("/../../..%s\n", path);
  } else if (!strcmp(name, "df")) {
    snprintf(path, sizeof path, "%s/full", home);
    printf("Filesystem 1024-blocks Used Available\n%s\n", access(path, F_OK) ? "disk 9 9 9999999" : "disk 9 9 1");
  }
  return 0;
}
