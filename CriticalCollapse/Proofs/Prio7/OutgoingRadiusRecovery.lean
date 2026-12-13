module

public import CriticalCollapse.Proofs.RrChainB.SourceOutgoing
public import CriticalCollapse.Proofs.LocPos.Positivity

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull RiEps

/-- Graph node RR-63-DB, second D2r (RR-63D-64C1 section 1.5):
the actual outgoing radius derivative is an integrating factor for the
commuted radius equation. Dividing by it cancels the undifferentiated
second radius difference. The loss is at most three on the closed
incoming segment, including at the centre or the cone endpoint. -/
theorem rr63Db_secondRadiusFromCommutedSource
    {D : Set (ℝ × ℝ)} {O r phi OE rE phiE : ℝ × ℝ → ℝ}
    {L u b v M : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    (hub : u ≤ b) (hM : 0 ≤ M)
    (hseg : ∀ s ∈ Icc u b, (s,v) ∈ D)
    (hV : ∀ s ∈ Icc u b, 1/4 ≤ partialV D rE (s,v) ∧ partialV D rE (s,v) ≤ 3/4)
    (hz : partialV D (partialV D (radiusDifference r rE)) (b,v) = 0)
    (hsource : ∀ s ∈ Icc u b,
      let p := (s,v)
      let q := partialV D (partialV D (radiusDifference r rE))
      let k := (L/2)*(OE p/partialV D rE p)*rE p
      |partialU D q p-k*q p| ≤ M) :
    |partialV D (partialV D (radiusDifference r rE)) (u,v)| ≤ 3*M*(b-u) := by
  let q := partialV D (partialV D (radiusDifference r rE))
  let j := partialV D rE
  let w := fun s => q (s,v)/j (s,v)
  let F := fun s => (partialU D q (s,v) -
    (L/2)*(OE (s,v)/j (s,v))*rE (s,v)*q (s,v))/j (s,v)
  have hD := he.2.1
  have hR : ContDiffOn ℝ 3 (radiusDifference r rE) D :=
    (he.2.2.2.1.of_le (by norm_num)).sub (hs.2.2.2.1.of_le (by norm_num))
  have hQ : ContDiffOn ℝ 1 q D := contDiffOn_partialV (contDiffOn_partialV hR hD) hD
  have hJ : ContDiffOn ℝ 1 j D :=
    contDiffOn_partialV (he.2.2.2.1.of_le (by norm_num)) hD
  have hJp (s : ℝ) (hs' : s ∈ Icc u b) : 0 < j (s,v) :=
    lt_of_lt_of_le (by norm_num) (hV s hs').1
  have hd : ∀ s ∈ Icc u b, HasDerivWithinAt w (F s) (Icc u b) s := by
    intro s hs'
    have hq := LocPos.hasDerivWithinAt_sliceU (hQ.differentiableOn (by norm_num) _ (hseg s hs')) hseg
    have hj := LocPos.hasDerivWithinAt_sliceU (hJ.differentiableOn (by norm_num) _ (hseg s hs')) hseg
    have hjp := hJp s hs'
    have hEq : partialU D j (s,v) = (L/2)*OE (s,v)*rE (s,v) := by
      have hWave := (he.2.2.2.2.2.2 _ (hseg s hs')).2.1
      change 2*partialU D j (s,v) = L*OE (s,v)*rE (s,v) at hWave
      linarith only [hWave]
    convert hq.div hj hjp.ne' using 1
    rw [hEq]
    dsimp only [F]
    field_simp
    <;> ring
  have hbound : ∀ s ∈ Icc u b, ‖F s‖ ≤ 4*M := by
    intro s hs'
    have hjp := hJp s hs'
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hjp]
    apply (div_le_iff₀ hjp).2
    exact (hsource s hs').trans (by
      have h := mul_le_mul_of_nonneg_left (hV s hs').1 (show 0 ≤ 4*M by positivity)
      linarith only [h])
  have hb : b ∈ Icc u b := ⟨hub,le_rfl⟩
  have hu : u ∈ Icc u b := ⟨le_rfl,hub⟩
  have hwz : w b = 0 := by dsimp [w,q]; rw [hz,zero_div]
  have hmean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (convex_Icc u b) hb hu
  rw [hwz,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hub),neg_sub] at hmean
  dsimp only [w] at hmean
  rw [abs_div,abs_of_pos (hJp u hu)] at hmean
  have h := (div_le_iff₀ (hJp u hu)).mp hmean
  exact h.trans (by
    have hmul := mul_le_mul_of_nonneg_left (hV u hu).2
      (show 0 ≤ 4*M*(b-u) by positivity)
    linarith only [hmul])


/-- Graph nodes RR-63-DB and RR-63-DC2 (RR-63D-64C1 section 1.5,
RR-63D-C2 section 3.8): the same commuted source majorant controls the
second and third radius jets. Only the second jet has the extra radius
factor. The dimensionless coefficient bound uses the segment length. -/
theorem rr63Db_radiusDifferenceSecondThirdOnSegment
    {D : Set (ℝ × ℝ)} {O r phi OE rE phiE : ℝ × ℝ → ℝ}
    {L u b v M J : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    (hub : u ≤ b) (hM : 0 ≤ M)
    (hseg : ∀ s ∈ Icc u b, (s,v) ∈ D)
    (hV : ∀ s ∈ Icc u b, 1/4 ≤ partialV D rE (s,v) ∧ partialV D rE (s,v) ≤ 3/4)
    (hz : partialV D (partialV D (radiusDifference r rE)) (b,v) = 0)
    (hgap : b-u ≤ 4*r (u,v)) :
    let q := partialV D (partialV D (radiusDifference r rE))
    let k := fun p => (L/2)*(OE p/partialV D rE p)*rE p
    (∀ s ∈ Icc u b, |partialU D q (s,v)-k (s,v)*q (s,v)| ≤ M) →
    |k (u,v)| * (b-u) ≤ J →
    |q (u,v)| ≤ 12*M*r (u,v) ∧
      |partialU D q (u,v)| ≤ (1+3*J)*M := by
  intro q k hsource hJ
  have hsecond := rr63Db_secondRadiusFromCommutedSource hs he hub hM hseg hV hz hsource
  have hthird := hsource u ⟨le_rfl,hub⟩
  have hprod : |k (u,v)*q (u,v)| ≤ 3*M*J := by
    rw [abs_mul]
    calc
      _ ≤ |k (u,v)| * (3*M*(b-u)) := mul_le_mul_of_nonneg_left hsecond (abs_nonneg _)
      _ = (3*M)*(|k (u,v)| * (b-u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hJ (by positivity)
  refine ⟨hsecond.trans ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hgap (show 0 ≤ 3*M by positivity)).trans_eq (by ring)
  · calc
      _ = |(partialU D q (u,v)-k (u,v)*q (u,v))+k (u,v)*q (u,v)| := by ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ M+3*M*J := add_le_add hthird hprod
      _ = _ := by ring

end CriticalCollapse.Prio7
