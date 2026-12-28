# Which tickets need somebody now?

Our ticket server gives me its tickets as JSON. Make me a command that picks the ones that matter.

    tickets tickets.json --today 2026-12-27 [--least high] [--label customer] [--json]

The file is what the server sent:

    [
      {"id": 7, "title": "Login fails", "priority": "high", "state": "in-progress",
       "labels": ["auth", "customer"], "opened": "2026-12-01", "assignee": "ida", "url": "https://..."},
      {"id": 9, "title": "Typo on the start page", "priority": "low", "state": "open",
       "labels": [], "opened": "2026-12-20", "url": "https://..."}
    ]

- The priorities are `low`, `normal`, `high` and `urgent`. The states are `open`, `in-progress`, `on-hold` and `closed`.
- `assignee` is missing if nobody has the ticket.
- The server sends more fields than these, and new ones appear.
- `--least` gives the lowest priority that I want to see. Without it: `normal`.
- `--label` shows only tickets with this label.
- Closed tickets are never shown.

The most urgent tickets come first; among equal ones the oldest first, then the lower number. One line for each:

    #7 high, in-progress, 26 days, ida: Login fails

If nobody has it, write `nobody`. A ticket needs an alarm, a `!` in front of the line, if

- it is urgent and nobody has it, or
- it is at least high, not on hold, and older than 14 days.

With `--json` print the chosen tickets as JSON instead, in the same order, with the words that the server uses, and only with `id`, `priority`, `state` and `days`.

A word that the server never used before, such as the priority `"critical"`, should stop the command with a message that says where it is.

Write tests too.
