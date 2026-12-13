module

public import CriticalCollapse.Proofs.P66ExtA.IngoingJetTransfer
public import CriticalCollapse.Proofs.P66ExtA.Ingoing
public import CriticalCollapse.Proofs.C3xCont212.Collar

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Geom LocRi191 C3xCont212
set_option autoImplicit false

/-- Graph nodes P66-CORNER and
P:exterior-region-epsilon-proposition#generalized-aux-bootstrap
(P66-CLOSE §4.2; P66-BOOTSTRAP §§1.2–1.3): every class-two exterior
development of the actual strip trace and common outgoing datum inherits
all incoming scalar/log-lapse jets through two, radius jets through three,
and the incoming tangential derivatives. The datum is smooth across zero;
no full rectangle or maximality is assumed. -/
theorem incomingDevelopment_jets_of_strip
    {a b lo W Λ : ℝ} {Ωs rs φs : ℝ × ℝ → ℝ}
    {XB XL X : ℝ → ℝ × ℝ × ℝ}
    (hd : RectangleData 2 a b 0 W XB XL) (hlo : lo < 0)
    (hs : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc lo 0) Ωs rs φs)
    (hr : ∀ p ∈ Icc a b ×ˢ Icc lo 0, 0 < rs p)
    (hB : ∀ u ∈ Icc a b, XB u = (rs (u,0),Real.log (Ωs (u,0)),φs (u,0)))
    (hXφ : ContDiffOn ℝ 3 (fun w => (X w).2.2) (Icc lo W))
    (hXω : ContDiffOn ℝ 3 (fun w => (X w).2.1) (Icc lo W))
    (hXr : ContDiffOn ℝ 4 (fun w => (X w).1) (Icc lo W))
    (hSdata : ∀ w ∈ Icc lo 0,
      (rs (b,w),Real.log (Ωs (b,w)),φs (b,w)) = X w)
    (hL : EqOn XL X (Icc 0 W))
    (d : BackwardDevelopment 2 Λ (kR a b 0 W) (dataR a b 0 W) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
      (fun p => (rectangleDatum b XB XL p).1)
      (fun p => (rectangleDatum b XB XL p).2.2)) :
    let D := d.domain
    let S := Icc a b ×ˢ Icc lo 0
    (∀ u ∈ Icc a b,
      d.lapse (u,0) = Ωs (u,0) ∧ d.radius (u,0) = rs (u,0) ∧
      d.scalar (u,0) = φs (u,0)) ∧
    (∀ u ∈ Icc a b,
      (∀ j ≤ 2, ((partialV D)^[j] d.scalar) (u,0) = ((partialV S)^[j] φs) (u,0)) ∧
      (∀ j ≤ 2, ((partialV D)^[j] (fun p => Real.log (d.lapse p))) (u,0) =
        ((partialV S)^[j] (fun p => Real.log (Ωs p))) (u,0)) ∧
      (∀ j ≤ 3, ((partialV D)^[j] d.radius) (u,0) = ((partialV S)^[j] rs) (u,0))) ∧
    (∀ u ∈ Icc a b,
      partialU D d.scalar (u,0) = partialU S φs (u,0) ∧
      partialU D d.radius (u,0) = partialU S rs (u,0)) := by
  have hb : b ∈ Icc a b := ⟨hd.u_lt.le,le_rfl⟩
  have hDatumB (u : ℝ) (hu : u ∈ Icc a b) :
      rectangleDatum b XB XL (u,0) = XB u := by
    by_cases he : u=b
    · simp only [rectangleDatum,he,ite_true]
      exact hd.corner.symm
    · simp only [rectangleDatum,he,ite_false]
  have hTrace : ∀ u ∈ Icc a b,
      d.lapse (u,0) = Ωs (u,0) ∧ d.radius (u,0) = rs (u,0) ∧ d.scalar (u,0) = φs (u,0) := by
    intro u hu
    have hp : (u,0) ∈ dataR a b 0 W := Or.inr ⟨hu,rfl⟩
    have hpos := hs.2.2.2.2.2.1 (u,0) ⟨hu,hlo.le,le_rfl⟩
    simpa only [hDatumB u hu,hB u hu,Real.exp_log hpos] using
      (show d.lapse (u,0) = _ ∧ d.radius (u,0) = _ ∧ d.scalar (u,0) = _ from
        ⟨d.data.1 hp,d.data.2.1 hp,d.data.2.2 hp⟩)
  have hLeft : ∀ w ∈ Icc 0 W,
      d.scalar (b,w) = (X w).2.2 ∧ Real.log (d.lapse (b,w)) = (X w).2.1 ∧
      d.radius (b,w) = (X w).1 := by
    intro w hw
    have hp : (b,w) ∈ dataR a b 0 W := Or.inl ⟨rfl,hw⟩
    have heΩ : d.lapse (b,w) = Real.exp ((X w).2.1) := by
      simpa only [rectangleDatum,ite_true,hL hw] using d.data.1 hp
    refine ⟨?_,?_,?_⟩
    · simpa only [rectangleDatum,ite_true,hL hw] using d.data.2.2 hp
    · rw [heΩ,Real.log_exp]
    · simpa only [rectangleDatum,ite_true,hL hw] using d.data.2.1 hp
  have hJets := ingoingJets_of_closedStrip (by omega : 2 ≤ 3) hd.u_lt hlo hd.xi_lt
    hs d.solution d.relativeOpen
    (fun u hu => d.contains (Or.inr ⟨hu,rfl⟩))
    (fun w hw => d.contains (Or.inl ⟨rfl,hw⟩)) hr
    (fun p hp => d.positive p hp (by simp))
    (fun u hu => ⟨(hTrace u hu).1.symm,(hTrace u hu).2.1.symm,(hTrace u hu).2.2.symm⟩)
    hXφ hXω hXr
    (fun w hw => ⟨congrArg (fun z => z.2.2) (hSdata w hw),
      congrArg (fun z => z.2.1) (hSdata w hw),congrArg Prod.fst (hSdata w hw)⟩) hLeft
  exact ⟨hTrace,hJets⟩

/-- Graph nodes P66-B and
P:exterior-region-epsilon-proposition#generalized-aux-bootstrap
(P66-BOOTSTRAP §1.3 B1–B7; P66-CLOSE §5.2): transfer all incoming
bootstrap rows and radius asymptotics from one actual closed strip to
any exterior development with the same trace and common smooth datum.
The radius comparability implication is derived numerically. These are
explicit analytic strip rows, not a renamed incomplete STRIP2-G premise. -/
theorem incomingDevelopment_rows_of_strip
    {a b lo W Λ q CH CB : ℝ} {Ωs rs φs : ℝ × ℝ → ℝ}
    {XB XL X : ℝ → ℝ × ℝ × ℝ}
    (hd : RectangleData 2 a b 0 W XB XL) (hlo : lo < 0) (hb : b < 0)
    (hq : 0 ≤ q) (hCB : 0 ≤ CB)
    (hs : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc lo 0) Ωs rs φs)
    (hr : ∀ p ∈ Icc a b ×ˢ Icc lo 0, 0 < rs p)
    (hB : ∀ u ∈ Icc a b, XB u = (rs (u,0),Real.log (Ωs (u,0)),φs (u,0)))
    (hXφ : ContDiffOn ℝ 3 (fun w => (X w).2.2) (Icc lo W))
    (hXω : ContDiffOn ℝ 3 (fun w => (X w).2.1) (Icc lo W))
    (hXr : ContDiffOn ℝ 4 (fun w => (X w).1) (Icc lo W))
    (hSdata : ∀ w ∈ Icc lo 0,
      (rs (b,w),Real.log (Ωs (b,w)),φs (b,w)) = X w)
    (hL : EqOn XL X (Icc 0 W))
    (hRows : let S := Icc a b ×ˢ Icc lo 0
      ∀ u ∈ Icc a b,
      |partialU S φs (u,0)| ≤ CH*|u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV S)^[j] φs) (u,0)| ≤ CH*|u|^((j:ℝ)*(q+1))) ∧
      (CH⁻¹*|u| ≤ rs (u,0) ∧ rs (u,0) ≤ CH*|u|) ∧
      (CH⁻¹ ≤ -partialU S rs (u,0) ∧ -partialU S rs (u,0) ≤ CH) ∧
      (CH⁻¹*|u|^((q+1)+1) ≤ partialV S rs (u,0) ∧ partialV S rs (u,0) ≤ CH*|u|^((q+1)+1)) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ 3 → |((partialV S)^[i] rs) (u,0)| ≤ CH*|u|^((i:ℝ)*(q+1)+1)) ∧
      (CH⁻¹*|u|^((q+1)-1) ≤ Ωs (u,0) ∧ Ωs (u,0) ≤ CH*|u|^((q+1)-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV S)^[j] (fun p => Real.log (Ωs p))) (u,0)| ≤ CH*|u|^((j:ℝ)*(q+1))))
    (hAsymptotic : let S := Icc a b ×ˢ Icc lo 0
      ∀ u ∈ Icc a b,
      |partialU S φs (u,0)| ≤ CB*|u|^(-1:ℝ) ∧
      |partialU S rs (u,0)+1/2| ≤ CB*|u|^(q+1) ∧
      |rs (u,0)+u/2| ≤ CB*|u|^(q+2))
    (d : BackwardDevelopment 2 Λ (kR a b 0 W) (dataR a b 0 W) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
      (fun p => (rectangleDatum b XB XL p).1)
      (fun p => (rectangleDatum b XB XL p).2.2)) :
    let D := d.domain
    (∀ u ∈ Icc a b,
      |partialU D d.scalar (u,0)| ≤ CH*|u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] d.scalar) (u,0)| ≤ CH*|u|^((j:ℝ)*(q+1))) ∧
      (CH⁻¹*|u| ≤ d.radius (u,0) ∧ d.radius (u,0) ≤ CH*|u|) ∧
      (CH⁻¹ ≤ -partialU D d.radius (u,0) ∧ -partialU D d.radius (u,0) ≤ CH) ∧
      (CH⁻¹*|u|^((q+1)+1) ≤ partialV D d.radius (u,0) ∧ partialV D d.radius (u,0) ≤ CH*|u|^((q+1)+1)) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ 3 → |((partialV D)^[i] d.radius) (u,0)| ≤ CH*|u|^((i:ℝ)*(q+1)+1)) ∧
      (CH⁻¹*|u|^((q+1)-1) ≤ d.lapse (u,0) ∧ d.lapse (u,0) ≤ CH*|u|^((q+1)-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] (fun p => Real.log (d.lapse p))) (u,0)| ≤ CH*|u|^((j:ℝ)*(q+1)))) ∧
    (∀ u ∈ Icc a b,
      |partialU D d.scalar (u,0)| ≤ CB*|u|^(-1:ℝ) ∧
      |partialU D d.radius (u,0)+1/2| ≤ CB*|u|^(q+1) ∧
      |d.radius (u,0)+u/2| ≤ CB*|u|^(q+2) ∧
      (CB*|a|^(q+1) ≤ 1/4 →
        |u|/4 ≤ d.radius (u,0) ∧ d.radius (u,0) ≤ 3*|u|/4 ∧
        1/4 ≤ -partialU D d.radius (u,0) ∧ -partialU D d.radius (u,0) ≤ 3/4)) := by
  obtain ⟨hTrace,hJets,hU⟩ := incomingDevelopment_jets_of_strip hd hlo hs hr hB
    hXφ hXω hXr hSdata hL d
  constructor
  · intro u hu
    obtain ⟨hφ,hω,hrJ⟩ := hJets u hu
    have hr1 : partialV d.domain d.radius (u,0) =
        partialV (Icc a b ×ˢ Icc lo 0) rs (u,0) := by
      simpa only [Function.iterate_one] using hrJ 1 (by omega)
    obtain ⟨hφu,hφRows,hrRows,huRows,hvRows,hrJets,hΩRows,hωRows⟩ := hRows u hu
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [(hU u hu).1] using hφu
    · intro j hj hj2
      rw [hφ j hj2]
      exact hφRows j hj hj2
    · simpa only [(hTrace u hu).2.1] using hrRows
    · simpa only [(hU u hu).2] using huRows
    · simpa only [hr1] using hvRows
    · intro i hi hi3
      rw [hrJ i hi3]
      exact hrJets i hi hi3
    · simpa only [(hTrace u hu).1] using hΩRows
    · intro j hj hj2
      rw [hω j hj2]
      exact hωRows j hj hj2
  · intro u hu
    have hA := hAsymptotic u hu
    rw [← (hU u hu).1,← (hU u hu).2,← (hTrace u hu).2.1] at hA
    refine ⟨hA.1,hA.2.1,hA.2.2,?_⟩
    intro hsmall
    have hu0 : u < 0 := hu.2.trans_lt hb
    have hau : |u| ≤ |a| := by
      rw [abs_of_neg hu0,abs_of_neg (hu.1.trans_lt hu0)]
      linarith [hu.1]
    have hsmallu : CB*|u|^(q+1) ≤ 1/4 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hau (by linarith)) hCB).trans hsmall
    exact ingoingComparability hu0 hCB hsmallu
      (by simpa only [show q+1+1=q+2 by ring] using hA.2.2) hA.2.1

end CriticalCollapse.P66ExtA
