# Counting full words and packed tail bytes

The programs come from piyushjha0409's 96–32 Pareto submission
`18240a89-77bf-4313-a0a4-7c2af178574b`. This proof accounts for
the branch costs of the same opening program across all 128 records
and ten levels of the cap.

Let F be the current forward byte count and T the current tail bit
count. The cost function is five times the number of complete forward
words plus four times the number of complete tail bytes. Each partial
write pays its fixed cost and the increase in that function. The
intermediate values cancel when composing the record and cap loops.
Empty tail fields take the short branch. The final flush also takes
the short branch if there are no pending bits.

With N cap frontier fields and P packed tail bytes, the joint bound is
P + N ≤ 1,089. Since F + P ≤ 69,365 and N ≤ 299, at most 61,925 cycles
are needed for 40N + 5 floor(F / 8) + 9P. Adding the fixed costs gives
142,576 opening cycles, 850,256,070 commitment cycles and 69,365 bytes.
