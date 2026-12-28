# What did we sell in each city?

Our shop system exports a table every month. Make me a command that turns it into a short report.

    sales orders.csv 2026-03

The table looks like this. There are about 30 columns in reality, and the shop system adds one now and then:

    Order no,day,city,amount,currency,rep,returned,note
    1001,2026-03-02,Bergen,120.50,EUR,ida,,
    1002,2026-03-02,Oslo,80,EUR,tom,,"late, twice"
    1003,2026-03-03,Bergen,99.50,EUR,ida,,
    1004,2026-04-01,Oslo,240.25,EUR,kim,,gift
    1005,2026-03-09,Voss,60,EUR,kim,2026-03-20,

- `returned` is the day on which the customer sent everything back. Such an order does not count.
- Only orders of the given month count.
- We have shops in Bergen, Oslo and Tromsø. Everything from elsewhere belongs into one line `other`.
- If a cell that you need is broken, stop and say in which line of the table it is.

For the table above:

    Bergen   2 orders   220.00   average 110.00   73.3%
    Oslo     1 orders    80.00   average  80.00   26.7%

The city with the highest total comes first, `other` always last. A city without orders has no line. The last column is the share of the month's total. If there was no order at all, print `no orders in 2026-03`.

At the end, one more line names the busiest sales people: everybody who has the highest number of orders in that month, by name, such as `most orders: ida (2)`.

Write tests too, also for the averages and shares as numbers, before they are turned into text.
