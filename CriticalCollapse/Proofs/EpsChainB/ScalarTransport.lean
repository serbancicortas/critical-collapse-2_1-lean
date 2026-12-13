module

public import CriticalCollapse.Proofs.NCData.DifferenceOperators
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.EpsChainB
open Set DoubleNull

/-- Graph node P:region-ii-epsilon-part-1-proposition#c1-difference-double-null,
exact transport step (II-F-CLOSE §4.2, TP and TQ): subtract the two scalar
wave equations with an outgoing chart multiplier depending only on V.
The mixed derivative interchange uses the within-domain convention. This
is an equation helper, not a numerical IIF-PHI estimate or a full-node
export. Both complete primitive solution carriers are retained. -/
theorem scalarDifference_transportIdentities
    {D : Set (ℝ × ℝ)} {Λ ε : ℝ}
    {Ω Ωε r rε φ φε : ℝ × ℝ → ℝ} {m : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hsolε : IsDoubleNullSolution 2 Λ D Ωε rε φε)
    (hclosure : D ⊆ closure (interior D))
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hr : r p ≠ 0) (hrε : rε p ≠ 0)
    (hm : DifferentiableAt ℝ m p.2) (hm0 : m p.2 ≠ 0) :
    let P := fun q => m q.2*partialV D φε q-(1-ε)*partialV D φ q
    let Q := fun q => partialU D φε q-(1-ε)*partialU D φ q
    let A := partialU D rε p/rε p
    let B := m p.2*partialV D rε p/rε p
    let Ab := partialU D r p/r p
    let Bb := partialV D r p/r p
    2*partialU D P p+A*P p = -B*Q p-
      (1-ε)*((A-Ab)*partialV D φ p+(B-Bb)*partialU D φ p) ∧
    2*partialV D Q p+(partialV D rε p/rε p)*Q p =
      -A*(m p.2)⁻¹*P p-
      (1-ε)*(A*(m p.2)⁻¹-Ab)*partialV D φ p-
      (1-ε)*(partialV D rε p/rε p-Bb)*partialU D φ p := by
  intro P Q A B Ab Bb
  have hD := hsol.2.1
  have hDp := hD p hp
  have hφ : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1
  have hφε : ContDiffOn ℝ 2 φε D := hsolε.2.2.2.2.1
  have dv := differentiableWithinAt_partialV hφ hD hp
  have dve := differentiableWithinAt_partialV hφε hD hp
  have du := differentiableWithinAt_partialU hφ hD hp
  have due := differentiableWithinAt_partialU hφε hD hp
  have hmf := hm.hasFDerivAt.comp p hasFDerivAt_snd
  have dm : DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => m q.2) D p :=
    hmf.differentiableAt.differentiableWithinAt
  have hmu : partialU D (fun q : ℝ × ℝ => m q.2) p = 0 := by
    have hh := partialU_eq_of_hasFDerivWithinAt hmf.hasFDerivWithinAt hDp
    simpa [Function.comp_def] using hh
  have hPu : partialU D P p =
      m p.2*partialU D (partialV D φε) p-(1-ε)*partialU D (partialV D φ) p := by
    dsimp only [P]
    rw [partialU_sub (f := fun q => m q.2*partialV D φε q)
      (g := fun q => (1-ε)*partialV D φ q) hDp (dm.mul dve) (dv.const_mul (1-ε)),
      partialU_mul (f := fun q : ℝ × ℝ => m q.2) (g := partialV D φε) hDp dm dve, hmu, GT03.partialU_const_mul (1-ε) hDp dv]
    ring
  have hQv : partialV D Q p =
      partialU D (partialV D φε) p-(1-ε)*partialU D (partialV D φ) p := by
    dsimp only [Q]
    rw [partialV_sub (f := partialU D φε) (g := fun q => (1-ε)*partialU D φ q)
      hDp due (du.const_mul (1-ε)),
      GT03.partialV_const_mul (1-ε) hDp du,
      Calc.partialV_partialU_comm hD hclosure hφε hp,
      Calc.partialV_partialU_comm hD hclosure hφ hp]
  have hw := (hsol.2.2.2.2.2.2 p hp).1
  have hwe := (hsolε.2.2.2.2.2.2 p hp).1
  have hb : 2*partialU D (partialV D φ) p =
      -Ab*partialV D φ p-Bb*partialU D φ p := by
    dsimp only [Ab,Bb]
    apply (mul_left_inj' hr).mp
    field_simp
    nlinarith only [hw]
  have he : 2*partialU D (partialV D φε) p =
      -A*partialV D φε p-(partialV D rε p/rε p)*partialU D φε p := by
    dsimp only [A]
    apply (mul_left_inj' hrε).mp
    field_simp
    nlinarith only [hwe]
  constructor
  · rw [hPu]
    dsimp only [P,Q,B]
    linear_combination m p.2*he-(1-ε)*hb
  · rw [hQv]
    dsimp only [P,Q]
    have hcancel : (m p.2)⁻¹*(m p.2) = 1 := inv_mul_cancel₀ hm0
    linear_combination he-(1-ε)*hb +
      (A*partialV D φε p)*hcancel

/-- Graph node P:region-ii-epsilon-part-1-proposition#difference-operators,
source L.2567–2572: the actual real-power multiplier is differentiable at
every negative V, without an integer assumption on n_epsilon. -/
theorem vEpsFactor_differentiableAt (n : ℕ) (ε : ℝ) {V : ℝ} (hV : V < 0) :
    DifferentiableAt ℝ (NCData.vEpsFactor n ε) V := by
  have hv : V ≠ 0 := hV.ne
  have habs : DifferentiableAt ℝ (fun t : ℝ => |t|) V := differentiableAt_abs hv
  have hp : 0 < |V|^((2 : ℝ)*(n : ℝ)) := Real.rpow_pos_of_pos (abs_pos.mpr hv) _
  have hd := habs.rpow_const (p := (2 : ℝ)*(n : ℝ)) (Or.inl (abs_ne_zero.mpr hv))
  have hb : DifferentiableAt ℝ (fun t => |B0.b0vOfV n t|) V := by
    simpa only [B0.b0vOfV, abs_neg, Real.abs_rpow_of_nonneg (abs_nonneg _), abs_abs] using hd
  have hb0 : |B0.b0vOfV n V| ≠ 0 := by
    simp only [B0.b0vOfV, abs_neg, abs_of_pos hp]
    exact hp.ne'
  exact (hb.rpow_const (Or.inl hb0)).const_mul (NCData.nEps n ε/(n : ℝ))

/-- Graph node P:region-ii-epsilon-part-1-proposition#difference-operators,
source L.2567–2572: n_epsilon and the multiplier are positive on the
source epsilon interval. No integrality of n_epsilon is required. -/
theorem vEpsFactor_pos {n : ℕ} (hn : 1 ≤ n) {ε V : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hV : V < 0) :
    0 < NCData.vEpsFactor n ε V := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hinv0 : 0 < 1/(2*(n : ℝ)) := by positivity
  have hinv1 : 1/(2*(n : ℝ)) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith
  have ha0 : 0 ≤ 1-1/(2*(n : ℝ)) := by linarith
  have ha1 : 1-1/(2*(n : ℝ)) < 1 := by linarith
  have hsq : (1-ε)^2 ≤ 1 := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hsq ha0
  have hden : 0 < 2*(1-(1-ε)^2*(1-1/(2*(n : ℝ)))) := by nlinarith
  have hne : 0 < NCData.nEps n ε := div_pos one_pos hden
  have hbase : 0 < |B0.b0vOfV n V| := by
    unfold B0.b0vOfV
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hV.ne) _)]
    exact Real.rpow_pos_of_pos (abs_pos.mpr hV.ne) _
  exact mul_pos (div_pos hne hn0) (Real.rpow_pos_of_pos hbase _)

/-- Graph node P:region-ii-epsilon-part-1-proposition#c1-difference-double-null,
II-F-CLOSE §4.2: TP and TQ for the actual source D_u,D_V operators and
multiplier. Its regularity, nonvanishing, and u-independence are proved,
rather than supplied as additional transport premises. This is an exact
identity helper; the numerical IIF estimates remain separate obligations. -/
theorem scalarDifference_sourceTransportIdentities
    {n : ℕ} (hn : 1 ≤ n) {D : Set (ℝ × ℝ)} {Λ ε : ℝ}
    {Ω Ωε r rε φ φε : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hsolε : IsDoubleNullSolution 2 Λ D Ωε rε φε)
    (hclosure : D ⊆ closure (interior D))
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hr : r p ≠ 0) (hrε : rε p ≠ 0)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hV : p.2 < 0) :
    let m := NCData.vEpsFactor n ε p.2
    let P := NCData.differenceV D n ε φε (fun q => (1-ε)*φ q)
    let Q := NCData.differenceU D φε (fun q => (1-ε)*φ q)
    let A := partialU D rε p/rε p
    let B := m*partialV D rε p/rε p
    let Ab := partialU D r p/r p
    let Bb := partialV D r p/r p
    2*partialU D P p+A*P p = -B*Q p-
      (1-ε)*((A-Ab)*partialV D φ p+(B-Bb)*partialU D φ p) ∧
    2*partialV D Q p+(partialV D rε p/rε p)*Q p =
      -A*m⁻¹*P p-(1-ε)*(A*m⁻¹-Ab)*partialV D φ p-
      (1-ε)*(partialV D rε p/rε p-Bb)*partialU D φ p := by
  intro m P Q A B Ab Bb
  have hD := hsol.2.1
  have hφ : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1
  have hP : EqOn P (fun q => NCData.vEpsFactor n ε q.2*partialV D φε q-
      (1-ε)*partialV D φ q) D := by
    intro q hq
    exact congrArg (fun t => NCData.vEpsFactor n ε q.2*partialV D φε q-t)
      (GT03.partialV_const_mul (1-ε) (hD q hq)
        ((hφ.differentiableOn (by norm_num)) q hq))
  have hQ : EqOn Q (fun q => partialU D φε q-(1-ε)*partialU D φ q) D := by
    intro q hq
    exact congrArg (fun t => partialU D φε q-t)
      (GT03.partialU_const_mul (1-ε) (hD q hq)
        ((hφ.differentiableOn (by norm_num)) q hq))
  rw [partialU_congr hP hp, partialV_congr hQ hp, hP hp, hQ hp]
  exact scalarDifference_transportIdentities hsol hsolε hclosure hp hr hrε
    (vEpsFactor_differentiableAt n ε hV) (vEpsFactor_pos hn hε hε1 hV).ne'

end CriticalCollapse.EpsChainB
