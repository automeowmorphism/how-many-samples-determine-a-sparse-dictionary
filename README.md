# The number of sparse codes that determine a dictionary

[Paper](paper.pdf) · [Lean statements](SparseChallenge.lean) · [Lean proof](Sparse)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Problem** ([Charles Garfinkle and Christopher Hillar, 2019](https://arxiv.org/abs/1606.06997), Section II): a dictionary is a real n × m matrix A, and a code is a vector x with at most k nonzero entries, where m, n ≥ 2k. We see only the products Ax. How many codes are needed to determine A and all the codes, up to the order and scale of the columns?

**Answer:** let the codes be chosen in advance, without knowing A, and let any 2k columns of A be independent. For 3 ≤ k ≤ √m, a list that works for every such A needs more than m²/(128k) codes, and 2²⁰ · m²/k are enough. For k = 2 the order is m^(3/2). To work for almost every A, 2m codes are enough, and fewer than m never are. If m > 2k and k is much larger than √m, our bounds for every such A leave a gap.

## Details

- **Constants:** they are far from optimal. For k ≥ 3, another upper bound, 16m² + m, is smaller unless k and m/k are both very large.
- **What it does not say:** the data are exact, we choose the codes, and we give no algorithm for finding A. The result does not say how many samples a sparse autoencoder needs.
- **Known before:** [Hillar and Sommer](https://arxiv.org/abs/1106.3616) proved that k · C(m,k)² codes are enough, where C(m,k) is the binomial coefficient. Garfinkle and Hillar gave a smaller number, for example m((k−1) · C(m,k) + 1), and also treated noise. For almost every A, a bound of about 3m may follow, under some conditions, from work of [Sitharam, Tarifi and Wang](https://arxiv.org/abs/1603.04109). We found no earlier lower bound of larger order than m, but may have missed one.
- **In Lean:** all our bounds above, up to simple arithmetic, with nothing assumed beyond Lean's standard axioms. Proposition 3.2 (a slightly better lower bound) and Remark 7.5 are proved only on paper.
- **Written by:** GPT-6.3 Astra and Claude Opus 5.6. The paper says what each contributed. Not peer reviewed.

## Checking the Lean proof

[`SparseChallenge.lean`](SparseChallenge.lean) holds only the definitions and the statements, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
