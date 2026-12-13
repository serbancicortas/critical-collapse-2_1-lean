module

public import CriticalCollapse.Proofs.RiiOwnerB.RegionGeometry
public import CriticalCollapse.Section4.ConeC0Minus
public import CriticalCollapse.Proofs.RiiOwnerA.RadiusProduct

@[expose] public section

namespace CriticalCollapse.Prio1

open Set

/-- Graph node RII-C0X (RII-MAIN-GAPS §5.5): the source coordinate relation
|v|^(c^2) = |V|^(2n-1). -/
theorem coordPower {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (p : ℝ × ℝ) :
    |(Eiib299.chartW n p).2|^(c^2) = |p.2|^(2*(n:ℝ)-1) := by
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hex : (2*(n:ℝ))*c^2 = 2*(n:ℝ)-1 := by rw [hc]; field_simp
  simp only [Eiib299.chartW,abs_neg,abs_of_nonneg (pow_nonneg (abs_nonneg p.2) _)]
  rw [← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg p.2)]
  push_cast
  rw [hex]

/-- Graph node RII-C0X (RII-MAIN-GAPS §5.5): the explicit source outgoing-radius
model in the regular V chart. The identity removes the apparent singularity
of the raw v-coordinate model. -/
theorem radiusModel_chart {n : ℕ} (hn : 4 ≤ n) {c Λ : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) {p : ℝ × ℝ} (hp : p.2 < 0) :
    (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*dvRA c Λ (Eiib299.chartW n p) =
      (n:ℝ)*|p.2|^(2*(n:ℝ)-1) +
        ((n:ℝ)*4^(-2*c^2-1/2)*|Λ|/(c^2+2))*|p.1|^(c^2+2) := by
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hy : 0 < |p.2| := abs_pos.mpr hp.ne
  have hex : 2*(n:ℝ)-1+(2*(n:ℝ))*(-c^2) = 0 := by
    rw [hc]
    field_simp
    ring
  have he : |p.2|^(2*(n:ℝ)-1)*|-(|p.2|^(2*n))|^(-c^2) = 1 := by
    rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ |p.2|^(2*n)),
      ← Real.rpow_natCast,← Real.rpow_mul hy.le,← Real.rpow_add hy]
    push_cast
    rw [hex,Real.rpow_zero]
  simp only [dvRA,Eiib299.chartW]
  calc
    _ = (n:ℝ)*|p.2|^(2*(n:ℝ)-1) +
      ((n:ℝ)*4^(-2*c^2-1/2)*|Λ|/(c^2+2))*|p.1|^(c^2+2)*
        (|p.2|^(2*(n:ℝ)-1)*|-(|p.2|^(2*n))|^(-c^2)) := by ring
    _ = _ := by rw [he,mul_one]

/-- Graph node RII-C0X (RII-MAIN-GAPS §5.5): both explicit leading model factors
extend continuously to the closed Region II carrier, with positive limits. -/
theorem radiusModels_continuous {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0) :
    let Q := regionIIV n c Λ uIn ∪ coneC0Minus uIn
    ContinuousOn (fun p : ℝ × ℝ =>
      ((4:ℝ)^(2*c^2-1/2)*|p.2|^(2*(n:ℝ)-1)*|p.1|^(-c^2)+
        |Λ|/(4*(c^2+2))*|p.1|^(2:ℕ))⁻¹) Q ∧
    ContinuousOn (fun p : ℝ × ℝ => (n:ℝ)*|p.2|^(2*(n:ℝ)-1)+
      ((n:ℝ)*4^(-2*c^2-1/2)*|Λ|/(c^2+2))*|p.1|^(c^2+2)) Q ∧
    ∀ p ∈ Q, 0 < (n:ℝ)*|p.2|^(2*(n:ℝ)-1)+
      ((n:ℝ)*4^(-2*c^2-1/2)*|Λ|/(c^2+2))*|p.1|^(c^2+2) := by
  intro Q
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hX (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < |p.1| := by
    rcases hp with hp | hp
    · exact abs_pos.mpr ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.1.ne
    · exact abs_pos.mpr hp.2.1.ne
  have hxp (a : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1|^a) Q :=
    continuous_fst.abs.continuousOn.rpow_const (fun p hp => Or.inl (hX p hp).ne')
  have hyp : ContinuousOn (fun p : ℝ × ℝ => |p.2|^(2*(n:ℝ)-1)) Q :=
    ((Real.continuous_rpow_const (by linarith : 0 ≤ 2*(n:ℝ)-1)).comp continuous_snd.abs).continuousOn
  have hden (p : ℝ × ℝ) (hp : p ∈ Q) :
      0 < (4:ℝ)^(2*c^2-1/2)*|p.2|^(2*(n:ℝ)-1)*|p.1|^(-c^2)+
        |Λ|/(4*(c^2+2))*|p.1|^(2:ℕ) := by
    have hx := hX p hp
    have hL := abs_pos.mpr hΛ.ne
    positivity
  refine ⟨(((hyp.const_mul _).mul (hxp _)).add
    ((continuous_fst.abs.pow 2).continuousOn.const_mul _)).inv₀
      (fun p hp => (hden p hp).ne'),
    (hyp.const_mul _).add ((hxp _).const_mul _),?_⟩
  intro p hp
  have hx := hX p hp
  have hL := abs_pos.mpr hΛ.ne
  positivity

end CriticalCollapse.Prio1
