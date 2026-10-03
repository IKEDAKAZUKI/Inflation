# Supplement to v34 guard accounting

The immutable v34 receipt and its historical logs are retained byte-for-byte.
The earlier total of 809 omitted four successful suites with legacy output formats.
Their counts are 23, 21, 50, and 36, adding 130 executions. The corrected total
for the same 24 suites is 939. A fresh structured rerun reproduced all 939 successes.
The accompanying JSON records each suite and its source/log hashes.
These numbers count executions. Nested or repeated cases remain executions,
and neither the former nor the corrected total measures paper completion.

The new guard reporter requires a recognized, unambiguous nonzero count and a
successful child exit. Unknown output formats cause failure. The historical
check_one.py reproduction is retained without editing its old evidence.
