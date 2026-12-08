# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Allouche et al.’s Question 62 on reflection complexity for binary digit sums modulo ℓ > 4

## Original statement

    For an integer $\ell>4$, put $t_\ell(i)=s_2(i)\bmod\ell$ for $i\ge0$, where $s_2(i)$ is the number of ones in the binary expansion of $i$ and $s_2(0)=0$. For each length $n$, let $\rho_{t_\ell}(n)$ count the distinct contiguous length-$n$ factors of $t_\ell$. Let $r_{t_\ell}(n)$ count the classes of these occurring factors under the equivalence $v=u$ or $v=u^R$, where $u^R$ reverses the letters of $u$.
    
    Does the equality
    $$r_{t_\ell}(n)=\rho_{t_\ell}(n)$$
    hold for every integer $\ell>4$ and every integer $n\ge3$?

## Source or original work

    Jean-Paul Allouche, John M. Campbell, Shuo Li, Jeffrey Shallit, Manon Stipulanti. The reflection complexity of sequences over finite alphabets. arXiv:2406.09302v4 (2025). §9, Question 62 and the following paragraph, p. 31. The full Question 62 asks how to generalize Theorem 56 using standard generalizations of the Thue–Morse sequence. The following paragraph reports that for the binary digit sum modulo 3, the two complexities agree at every length n ≥ 3. It says that “a similar property” appears to hold when counting binary ones modulo ℓ > 4. This subquestion carries the stated equality and its length bound over to that range. The same passage first appears as Question 64 and its following paragraph in v1 (2024), by Jean-Paul Allouche, John M. Campbell, Jeffrey Shallit and Manon Stipulanti.

## Definitions and assumptions

    The sequence is indexed by the nonnegative integers and takes values in $\{0,\ldots,\ell-1\}$. The digit base is $2$, the modulus satisfies $\ell>4$, and the factor length satisfies $n\ge3$.
