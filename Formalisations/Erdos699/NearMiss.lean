/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Formalisations.Erdos699.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.Primality
import Mathlib.Tactic.NormNum.Prime

/-!
# Erdős Problem 699: exceptions to the strong form at powers of two

Erdős and Szekeres asked whether, for `1 ≤ i < j ≤ n / 2`, there is always a prime `p ≥ i`
dividing both `C(n, i)` and `C(n, j)`, and whether one can even take `p > i` apart from a finite
list of exceptional triples `(n, i, j)`.

This file is about the exceptions to the strong form (`p > i`) with `i = 2` and `n = 2 ^ a`.
Here `C(n, 2) = 2 ^ (a - 1) * (2 ^ a - 1)`, so the only odd primes available are the prime factors
of the Mersenne number `2 ^ a - 1`. When `2 ^ a - 1 = P * Q` is a product of two primes, a suitable
`j` can avoid both of them.

## Main results

* `Erdos699.not_dvd_choose_of_dominated`: a checkable form of Lucas' theorem: if every base-`p`
  digit of `k` is at most the corresponding digit of `n`, then `p ∤ C(n, k)`.
* `Erdos699.not_strictGood_two_pow`: the criterion described above.
* `Erdos699.not_strictGood_two_pow_4`, `…_9`, `…_11`, `…_41`: the previously known exceptions
  `(16, 2, 6)`, `(512, 2, 147)`, `(2048, 2, 713)` and `(2 ^ 41, 2, 285920731515)`.
* `Erdos699.not_strictGood_two_pow_67`, `…_101`, `…_137`, `…_149`, `…_227`, `…_523`, `…_727`:
  seven further exceptions, at `n = 2 ^ 67`, `2 ^ 101`, `2 ^ 137`, `2 ^ 149`, `2 ^ 227`,
  `2 ^ 523` and `2 ^ 727`.
* `Erdos699.not_strictGood_two_pow_997`: one more, at `n = 2 ^ 997`, under the hypothesis that the
  244-digit cofactor of `2 ^ 997 - 1` is prime (which is known, but not re-proved here).
* `Erdos699.mem_exceptionalSet`: any finite exceptional set for the strong form must contain all
  eleven unconditional triples.

None of these is a counterexample to Erdős Problem 699 itself: in each case the prime `p = 2 = i`
divides both binomial coefficients (see `Erdos699.good_of_le_two`).
-/

namespace Erdos699

open Nat

/-! ### A checkable form of Lucas' theorem -/

/-- `dominated p f n k` checks that each of the lowest `f` base-`p` digits of `k` is at most the
corresponding digit of `n`, and that `k` has no further digits. -/
def dominated (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, k => k == 0
  | f + 1, n, k => decide (k % p ≤ n % p) && dominated p f (n / p) (k / p)

/-- A prime `p` does not divide `C(m, k)` when `k ≤ m < p`. -/
theorem not_dvd_choose_of_lt {p m k : ℕ} (hp : p.Prime) (hkm : k ≤ m) (hmp : m < p) :
    ¬ p ∣ m.choose k := by
  intro h
  have h1 : p ∣ m ! := by
    rw [← Nat.choose_mul_factorial_mul_factorial hkm]
    exact (h.mul_right _).mul_right _
  have := (Nat.Prime.dvd_factorial hp).1 h1
  omega

/-- **Lucas' theorem, checkable form.** If the base-`p` digits of `k` are dominated by those of
`n`, then the prime `p` does not divide `C(n, k)`. -/
theorem not_dvd_choose_of_dominated {p : ℕ} (hp : p.Prime) :
    ∀ (f n k : ℕ), dominated p f n k = true → ¬ p ∣ n.choose k
  | 0, n, k, h => by
    have hk : k = 0 := by simpa [dominated] using h
    subst hk
    simpa using hp.ne_one
  | f + 1, n, k, h => by
    simp only [dominated, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have : Fact p.Prime := ⟨hp⟩
    intro hd
    have hl : n.choose k ≡ (n % p).choose (k % p) * (n / p).choose (k / p) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have hd' : p ∣ (n % p).choose (k % p) * (n / p).choose (k / p) := (hl.dvd_iff dvd_rfl).1 hd
    rcases (Nat.Prime.dvd_mul hp).1 hd' with h3 | h3
    · exact not_dvd_choose_of_lt hp h1 (Nat.mod_lt _ hp.pos) h3
    · exact not_dvd_choose_of_dominated hp f _ _ h2 h3

/-! ### The criterion -/

/-- **Criterion for exceptions with `i = 2`.** Suppose `2 ^ a - 1 = P * Q` with `P` and `Q` prime,
and neither divides `C(2 ^ a, j)`. Then no odd prime divides both `C(2 ^ a, 2)` and
`C(2 ^ a, j)`. -/
theorem not_strictGood_two_pow {a j P Q : ℕ} (hP : P.Prime) (hQ : Q.Prime)
    (hPQ : 2 ^ a - 1 = P * Q) (hjP : ¬ P ∣ (2 ^ a).choose j) (hjQ : ¬ Q ∣ (2 ^ a).choose j) :
    ¬ StrictGood (2 ^ a) 2 j := by
  rintro ⟨p, hp, h2p, hd⟩
  have hd2 : p ∣ (2 ^ a).choose 2 := hd.trans (Nat.gcd_dvd_left _ _)
  have hdj : p ∣ (2 ^ a).choose j := hd.trans (Nat.gcd_dvd_right _ _)
  have h1 : p ∣ 2 ^ a * (2 ^ a - 1) := by
    have h2 : (2 ^ a).choose 2 * 2 = 2 ^ a * (2 ^ a - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
    exact h2 ▸ hd2.mul_right 2
  rcases (Nat.Prime.dvd_mul hp).1 h1 with h3 | h3
  · have h4 : p ∣ 2 := hp.dvd_of_dvd_pow h3
    have := Nat.le_of_dvd (by norm_num) h4
    omega
  · rw [hPQ] at h3
    rcases (Nat.Prime.dvd_mul hp).1 h3 with h4 | h4
    · exact hjP ((Nat.prime_dvd_prime_iff_eq hp hP).1 h4 ▸ hdj)
    · exact hjQ ((Nat.prime_dvd_prime_iff_eq hp hQ).1 h4 ▸ hdj)

/-! ### The prime factors of the Mersenne numbers involved -/

theorem prime_13367 : Nat.Prime 13367 := by primality
theorem prime_164511353 : Nat.Prime 164511353 := by primality
theorem prime_193707721 : Nat.Prime 193707721 := by primality
theorem prime_761838257287 : Nat.Prime 761838257287 := by primality
theorem prime_7432339208719 : Nat.Prime 7432339208719 := by primality
theorem prime_341117531003194129 : Nat.Prime 341117531003194129 := by primality
theorem prime_32032215596496435569 : Nat.Prime 32032215596496435569 := by primality
theorem prime_5439042183600204290159 : Nat.Prime 5439042183600204290159 := by primality
theorem prime_86656268566282183151 : Nat.Prime 86656268566282183151 := by primality
theorem prime_8235109336690846723986161 : Nat.Prime 8235109336690846723986161 := by primality

/-- The 17-digit prime factor of `2 ^ 227 - 1`. -/
theorem prime_P227 : Nat.Prime
    26986333437777017 := by
  primality (cert := .search { factors := [
    7812551, 1218757957] })

/-- The 52-digit prime factor of `2 ^ 227 - 1`. -/
theorem prime_Q227 : Nat.Prime
    7992177738205979626491506950867720953545660121688631 := by
  primality (cert := .search { factors := [
    2417, 6451, 7307, 15427, 24517, 225299, 51339727, 1232153449, 11627230793, 58471012932973,
    89343446586991, 358746578887223, 629288275613239038714753119371,
    79290322727268118878058893040747] })

/-- The 57-digit prime factor of `2 ^ 997 - 1`. -/
theorem prime_P997 : Nat.Prime
    167560816514084819488737767976263150405095191554732902607 := by
  primality (cert := .search { factors := [
    1117, 1693, 2221, 4651, 30161, 23175517, 26841407, 66758819, 4001057501388589,
    48012690016663069, 1630629574772683031, 86422842029993524201, 26938574556855043656546913,
    1909048702221034719050351198721603841069020040661,
    84032505774365506263158359065327557876176124149815899] })

/-- The 69-digit prime factor of `2 ^ 523 - 1`. -/
theorem prime_P523 : Nat.Prime
    160188778313202118610543685368878688932828701136501444932217468039063 := by
  primality (cert := .search { factors := [
    1697, 4759, 206249, 862249, 1525873, 2066551, 15316351, 108467129, 3767822347,
    7877057376209393, 13093594291836941, 6975335691027713329, 79834181804307294870204091] })

/-- The 90-digit prime factor of `2 ^ 523 - 1`. -/
theorem prime_Q523 : Nat.Prime
    171417691861249198128317096534322116476165056718630345094896620367860006486977101859504089 := by
  primality (cert := .search { factors := [
    1321, 1409, 1487, 1499, 2819, 4957, 7129, 12101, 24203, 28517, 29741, 37813, 48407, 415631,
    907513, 1588163, 7481359, 119791717, 346260007, 718750303, 1750638007, 138465579319,
    5695956229133, 233201267074403, 38500327744256720753, 77000655488513441507,
    32349139974684497036511089889187, 1361819408144719449481389286120184635103,
    3427077365678068013828047118678935346022043098254262290927] })

/-- The 98-digit prime factor of `2 ^ 727 - 1`. -/
theorem prime_P727 : Nat.Prime
    17606291711815434037934881872331611670777491166445300472749449436575622328171096762265466521858927 := by
  primality (cert := .search { factors := [
    1151, 1321, 1459, 1483, 1759, 2039, 2897, 4159, 4663, 6911, 8387, 26263, 27529, 27947,
    28867, 43633, 75323, 136453, 174533, 223577, 346787093, 926770231, 32549889467,
    73658966837, 33877195768817, 1493786611256120143, 3446607317778383051693,
    2109778630646317174198939477, 10231542111238616880222400518382715021920552625209] })

/-- The 122-digit prime factor of `2 ^ 727 - 1`. -/
theorem prime_Q727 : Nat.Prime
    40099499726183758517891939428601665707063794593443940689888526556802581529262728143398959743444150539520890742947533452401 := by
  primality (cert := .search { factors := [
    1063, 1777, 2659, 2803, 4951, 7043, 7109, 12799, 14657, 26591, 58411, 75431, 99527, 183119,
    306011, 366239, 596663, 733823, 903547, 10409479, 375189887, 38098693141, 43951625717,
    51132786641, 85043830961, 121561523389, 299146688069, 359724340669, 1020525971533,
    31702327717421, 42862090804387, 230223578028161, 1028690179305289, 3804279326090521,
    2364136376741202233,
    13101279460149985613336046228961056374816895679158362221589992580073700588447877] })

/-! ### Previously known exceptions -/

/-- `(16, 2, 6)`: here `2 ^ 4 - 1 = 3 * 5`. -/
theorem not_strictGood_two_pow_4 : ¬ StrictGood (2 ^ 4) 2 6 :=
  not_strictGood_two_pow (P := 3) (Q := 5) Nat.prime_three Nat.prime_five (by norm_num)
    (not_dvd_choose_of_dominated Nat.prime_three 4 _ _ (by decide))
    (not_dvd_choose_of_dominated Nat.prime_five 4 _ _ (by decide))

/-- `(512, 2, 147)`: here `2 ^ 9 - 1 = 7 * 73`. -/
theorem not_strictGood_two_pow_9 : ¬ StrictGood (2 ^ 9) 2 147 :=
  not_strictGood_two_pow (P := 7) (Q := 73) (by norm_num) (by norm_num) (by norm_num)
    (not_dvd_choose_of_dominated (by norm_num) 4 _ _ (by decide))
    (not_dvd_choose_of_dominated (by norm_num) 4 _ _ (by decide))

/-- `(2048, 2, 713)`: here `2 ^ 11 - 1 = 23 * 89`. -/
theorem not_strictGood_two_pow_11 : ¬ StrictGood (2 ^ 11) 2 713 :=
  not_strictGood_two_pow (P := 23) (Q := 89) (by norm_num) (by norm_num) (by norm_num)
    (not_dvd_choose_of_dominated (by norm_num) 4 _ _ (by decide))
    (not_dvd_choose_of_dominated (by norm_num) 4 _ _ (by decide))

/-- `(2 ^ 41, 2, 285920731515)`: here `2 ^ 41 - 1 = 13367 * 164511353`. -/
theorem not_strictGood_two_pow_41 : ¬ StrictGood (2 ^ 41) 2 285920731515 :=
  not_strictGood_two_pow prime_13367 prime_164511353 (by norm_num)
    (not_dvd_choose_of_dominated prime_13367 4 _ _ (by decide))
    (not_dvd_choose_of_dominated prime_164511353 4 _ _ (by decide))

/-! ### Seven further exceptions -/

/-- `(2 ^ 67, 2, 23206563898901803639)`: here `2 ^ 67 - 1 = 193707721 * 761838257287`
(Cole's factorisation of 1903). -/
theorem not_strictGood_two_pow_67 : ¬ StrictGood (2 ^ 67) 2 23206563898901803639 :=
  not_strictGood_two_pow prime_193707721 prime_761838257287 (by norm_num)
    (not_dvd_choose_of_dominated prime_193707721 4 _ _ (by decide))
    (not_dvd_choose_of_dominated prime_761838257287 4 _ _ (by decide))

/-- `(2 ^ 101, 2, 137177249633792241973877360183)`: here
`2 ^ 101 - 1 = 7432339208719 * 341117531003194129`. -/
theorem not_strictGood_two_pow_101 :
    ¬ StrictGood (2 ^ 101) 2 137177249633792241973877360183 :=
  not_strictGood_two_pow prime_7432339208719 prime_341117531003194129 (by norm_num)
    (not_dvd_choose_of_dominated prime_7432339208719 4 _ _ (by decide))
    (not_dvd_choose_of_dominated prime_341117531003194129 4 _ _ (by decide))

/-- `(2 ^ 137, 2, 16141961986503368055107762054812561012816)`: here
`2 ^ 137 - 1 = 32032215596496435569 * 5439042183600204290159`. -/
theorem not_strictGood_two_pow_137 :
    ¬ StrictGood (2 ^ 137) 2 16141961986503368055107762054812561012816 :=
  not_strictGood_two_pow prime_32032215596496435569 prime_5439042183600204290159 (by norm_num)
    (not_dvd_choose_of_dominated prime_32032215596496435569 4 _ _ (by decide))
    (not_dvd_choose_of_dominated prime_5439042183600204290159 4 _ _ (by decide))

/-- `(2 ^ 149, 2, 128187607486771957240347442690809417317798185)`: here
`2 ^ 149 - 1 = 86656268566282183151 * 8235109336690846723986161`. -/
theorem not_strictGood_two_pow_149 :
    ¬ StrictGood (2 ^ 149) 2 128187607486771957240347442690809417317798185 :=
  not_strictGood_two_pow prime_86656268566282183151 prime_8235109336690846723986161
    (by norm_num)
    (not_dvd_choose_of_dominated prime_86656268566282183151 4 _ _ (by decide))
    (not_dvd_choose_of_dominated prime_8235109336690846723986161 4 _ _ (by decide))

/-- `(2 ^ 227, 2, 101300084359891653057791615262224317072042311693978602118916606877065)`: here
`2 ^ 227 - 1` is the product of a 17-digit and a 52-digit prime. -/
theorem not_strictGood_two_pow_227 :
    ¬ StrictGood (2 ^ 227) 2 101300084359891653057791615262224317072042311693978602118916606877065 :=
  not_strictGood_two_pow prime_P227 prime_Q227 (by norm_num)
    (not_dvd_choose_of_dominated prime_P227 8 _ _ (by decide))
    (not_dvd_choose_of_dominated prime_Q227 8 _ _ (by decide))

set_option exponentiation.threshold 1024 in
/-- `(2 ^ 523, 2, j)` for the 157-digit number `j` below: here `2 ^ 523 - 1` is the product of a
69-digit and a 90-digit prime. -/
theorem not_strictGood_two_pow_523 : ¬ StrictGood (2 ^ 523) 2
    3018401707622821555975113160638600178746907855615063250768801673832388607299990197800019597058348516632807903753972018403977531065458171058891255894104599085 :=
  not_strictGood_two_pow prime_P523 prime_Q523 (by norm_num)
    (not_dvd_choose_of_dominated prime_P523 4 _ _ (by decide))
    (not_dvd_choose_of_dominated prime_Q523 4 _ _ (by decide))

set_option exponentiation.threshold 1024 in
/-- `(2 ^ 727, 2, j)` for the 219-digit number `j` below: here `2 ^ 727 - 1` is the product of a
98-digit and a 122-digit prime. -/
theorem not_strictGood_two_pow_727 : ¬ StrictGood (2 ^ 727) 2
    276591027437978001843985695621860585456820099257044429015296497541135979870107475452951774061481714154189184248199231727605485190955639022636034107335948888820784531790229248560292636395592328633798860612150541775511003 :=
  not_strictGood_two_pow prime_P727 prime_Q727 (by norm_num)
    (not_dvd_choose_of_dominated prime_P727 4 _ _ (by decide))
    (not_dvd_choose_of_dominated prime_Q727 4 _ _ (by decide))

/-! ### One more exception, assuming a primality that is not re-proved here

`2 ^ 997 - 1` is the product of a 57-digit prime and a 244-digit number. That 244-digit number is
recorded as prime in the factorisation tables of the Cunningham project, but certifying it with
the method used above would need the factorisation of a 238-digit number, so its primality is a
hypothesis of the next theorem. -/

set_option exponentiation.threshold 1024 in
/-- `(2 ^ 997, 2, j)` for the 300-digit number `j` below is an exception to the strong form,
provided the 244-digit cofactor of `2 ^ 997 - 1` is prime. -/
theorem not_strictGood_two_pow_997
    (hQ : Nat.Prime
      7993430605360222292860936960123884061988016846627213757686887976005930025638602973712891518592878944687759622084106508783413855778177367022158878920741413700868182301410439178049533828082651513160945607018874830040978453228378816647358334681553) :
    ¬ StrictGood (2 ^ 997) 2
      496713894223739736766728285189906887460675453033298664309843770500861788083630151975051390445160036340305627075321320981092586903686941751920839681237284833626107684751360098058447194261547180001347190884359371891801104249787328956710103343039691227572975533409157121125708297370470745017685714762307 :=
  not_strictGood_two_pow prime_P997 hQ (by norm_num)
    (not_dvd_choose_of_dominated prime_P997 8 _ _ (by decide))
    (not_dvd_choose_of_dominated hQ 8 _ _ (by decide))

/-! ### What this means for the strong form -/

/-- The eleven exceptional triples proved unconditionally in this file. -/
def knownExceptions : List (ℕ × ℕ × ℕ) :=
  [(2 ^ 4, 2, 6), (2 ^ 9, 2, 147), (2 ^ 11, 2, 713), (2 ^ 41, 2, 285920731515),
   (2 ^ 67, 2, 23206563898901803639), (2 ^ 101, 2, 137177249633792241973877360183),
   (2 ^ 137, 2, 16141961986503368055107762054812561012816),
   (2 ^ 149, 2, 128187607486771957240347442690809417317798185),
   (2 ^ 227, 2, 101300084359891653057791615262224317072042311693978602118916606877065),
   (2 ^ 523, 2,
    3018401707622821555975113160638600178746907855615063250768801673832388607299990197800019597058348516632807903753972018403977531065458171058891255894104599085),
   (2 ^ 727, 2,
    276591027437978001843985695621860585456820099257044429015296497541135979870107475452951774061481714154189184248199231727605485190955639022636034107335948888820784531790229248560292636395592328633798860612150541775511003)]

set_option exponentiation.threshold 1024 in
/-- Each of the eleven triples is a genuine instance `1 ≤ i < j ≤ n / 2` of the problem where the
strong form fails. -/
theorem knownExceptions_spec :
    ∀ t ∈ knownExceptions, 1 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ t.1 / 2 ∧
      ¬ StrictGood t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [knownExceptions, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by norm_num, by norm_num, not_strictGood_two_pow_4⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, not_strictGood_two_pow_9⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, not_strictGood_two_pow_11⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, not_strictGood_two_pow_41⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, not_strictGood_two_pow_67⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, not_strictGood_two_pow_101⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, not_strictGood_two_pow_137⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, not_strictGood_two_pow_149⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, not_strictGood_two_pow_227⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, not_strictGood_two_pow_523⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, not_strictGood_two_pow_727⟩

/-- Any exceptional set `E` for the Erdős–Szekeres strengthening (in the form stated in
`google-deepmind/formal-conjectures`) must contain all eleven triples. -/
theorem mem_exceptionalSet {E : Finset (ℕ × ℕ × ℕ)}
    (hE : ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → (n, i, j) ∉ E →
      ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)) :
    ∀ t ∈ knownExceptions, t ∈ E := by
  intro t ht
  obtain ⟨h1, h2, h3, h4⟩ := knownExceptions_spec t ht
  by_contra hmem
  exact h4 (hE t.1 t.2.1 t.2.2 h1 h2 h3 hmem)

end Erdos699
