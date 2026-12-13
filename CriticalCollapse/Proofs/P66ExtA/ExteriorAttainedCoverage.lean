module

public import CriticalCollapse.Proofs.P66ExtA.ExteriorMaximalCoverage
public import CriticalCollapse.Proofs.P66ExtA.Corner
public import CriticalCollapse.Proofs.C3xCont212.Collar

@[expose] public section
namespace CriticalCollapse.P66ExtA

open Set Geom LocRi191 C3xCont212
set_option autoImplicit false

/-- Graph nodes P66-CORNER and P66-APP (P66-CLOSE §§4.2, 6).
A full-width exterior solution with the attained outgoing datum and
the actual incoming trace agrees with the maximal mixed development.
Smoothness of the common outgoing datum supplies the corner jets,
and the triangular transport equations give the remaining seam jets. -/
theorem exteriorMaximalCoverage_of_attainedData
    {a b lo seam top Λ : ℝ} (hab : a < b) (hb : b < seam) (hW : seam < top) (hΛ : Λ < 0)
    {c : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b top) (dataM a b top) centerLine c Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d) (hlo : lo < seam)
    (hstrip : (Icc a b ×ˢ Icc lo seam) ⊆ d.domain)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hR : IsDoubleNullSolution 3 Λ (kR a b seam top) Ω r φ)
    (hpos : ∀ p ∈ kR a b seam top, 0 < r p)
    (hout : ∀ w ∈ Icc seam top, Ω (b,w) = Ωd (b,w) ∧ r (b,w) = rd (b,w) ∧
      φ (b,w) = φd (b,w))
    (hStripPos : ∀ p ∈ Icc a b ×ˢ Icc lo seam, 0 < d.radius p)
    (hTrace : ∀ u ∈ Icc a b, d.lapse (u,seam) = Ω (u,seam) ∧
      d.radius (u,seam) = r (u,seam) ∧ d.scalar (u,seam) = φ (u,seam))
    (hL : ContDiffOn ℝ 3 (fun w => Real.log (Ωd (b,w))) (Icc lo top))
    (hF : ContDiffOn ℝ 4 (fun w => rd (b,w)) (Icc lo top))
    (hP : ContDiffOn ℝ 3 (fun w => φd (b,w)) (Icc lo top)) :
    d.domain = kM a b top ∧
    kR a b seam top ⊆ d.domain ∧ EqOn d.lapse Ω (kR a b seam top) ∧
    EqOn d.radius r (kR a b seam top) ∧ EqOn d.scalar φ (kR a b seam top) ∧
    (∀ j ≤ 3, EqOn ((partialV d.domain)^[j] d.scalar)
      ((partialV (kR a b seam top))^[j] φ) (kR a b seam top)) ∧
    (∀ j ≤ 3, EqOn ((partialV d.domain)^[j] (fun p => Real.log (d.lapse p)))
      ((partialV (kR a b seam top))^[j] (fun p => Real.log (Ω p))) (kR a b seam top)) ∧
    (∀ j ≤ 4, EqOn ((partialV d.domain)^[j] d.radius)
      ((partialV (kR a b seam top))^[j] r) (kR a b seam top)) ∧
    (∀ j < 3, EqOn (partialU d.domain ((partialV d.domain)^[j] d.scalar))
      (partialU (kR a b seam top) ((partialV (kR a b seam top))^[j] φ))
      (kR a b seam top)) ∧
    EqOn (partialU d.domain d.radius) (partialU (kR a b seam top) r)
      (kR a b seam top) := by
  let S := Icc a b ×ˢ Icc lo seam
  let R := kR a b seam top
  have hS := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hlo)
  have hRS := uniqueDiffOn_Icc hW
  have hs := Model2.isDoubleNullSolution_mono d.solution hstrip hS
  have hbmem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hneg : ∀ w ∈ Icc lo seam,
      d.lapse (b,w) = Ωd (b,w) ∧ d.radius (b,w) = rd (b,w) ∧
        d.scalar (b,w) = φd (b,w) := by
    intro w hw
    have hk := d.sub (hstrip (show (b,w) ∈ S from ⟨hbmem,hw⟩))
    have hd : (b,w) ∈ dataM a b top := Or.inr ⟨rfl,hk.2.2⟩
    exact ⟨d.data.1 hd,d.data.2.1 hd,d.data.2.2 hd⟩
  have matchJet {k : ℕ} {F G : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
      (hFS : ContDiffOn ℝ k F S) (hGR : ContDiffOn ℝ k G R)
      (hf : ContDiffOn ℝ k f (Icc lo top))
      (hleft : ∀ w ∈ Icc lo seam, F (b,w) = f w)
      (hright : ∀ w ∈ Icc seam top, G (b,w) = f w) :
      ∀ j ≤ k, ((partialV S)^[j] F) (b,seam) = ((partialV R)^[j] G) (b,seam) := by
    intro j hj
    have hj' : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast hj
    have hseamL : seam ∈ Icc lo seam := ⟨hlo.le,le_rfl⟩
    have hseamR : seam ∈ Icc seam top := ⟨le_rfl,hW.le⟩
    change ((partialV (Icc a b ×ˢ Icc lo seam))^[j] F) (b,seam) =
      ((partialV (Icc a b ×ˢ Icc seam top))^[j] G) (b,seam)
    rw [GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hlo) hS hbmem j
        (hFS.of_le hj') seam hseamL,
      GGGou2.iterate_partialV_edge hRS hR.2.1 hbmem j
        (hGR.of_le hj') seam hseamR,
      iteratedDerivWithin_congr hleft hseamL,
      iteratedDerivWithin_congr hright hseamR]
    have hAll := uniqueDiffOn_Icc (hlo.trans hW)
    exact (intervalJets_subset (Icc_subset_Icc le_rfl hW.le)
      (uniqueDiffOn_Icc hlo) hAll (hf.of_le hj') hseamL).trans
      (intervalJets_subset (Icc_subset_Icc hlo.le le_rfl)
        hRS hAll (hf.of_le hj') hseamR).symm
  let N : Bnc04b.AuxiliaryJetInterface 3 Λ := {
    a := a
    b := b
    x0 := seam
    J := Icc lo seam
    K := Icc seam top
    ab := hab
    ordJ := ordConnected_Icc
    ordK := ordConnected_Icc
    nontrivJ := ⟨lo,⟨le_rfl,hlo.le⟩,seam,⟨hlo.le,le_rfl⟩,hlo.ne⟩
    nontrivK := ⟨seam,⟨le_rfl,hW.le⟩,top,⟨hW.le,le_rfl⟩,hW.ne⟩
    memJ := ⟨hlo.le,le_rfl⟩
    memK := ⟨le_rfl,hW.le⟩
    left := ⟨d.lapse,d.radius,d.scalar,hs,hStripPos⟩
    right := ⟨Ω,r,φ,hR,hpos⟩
    lapse := fun u hu => (hTrace u hu).1
    radius := fun u hu => (hTrace u hu).2.1
    scalar := fun u hu => (hTrace u hu).2.2 }
  have hPJ := matchJet hs.2.2.2.2.1 hR.2.2.2.2.1 hP
    (fun w hw => (hneg w hw).2.2) (fun w hw => (hout w hw).2.2)
  have hLJ := matchJet
    (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne'))
    (hR.2.2.1.log (fun p hp => (hR.2.2.2.2.2.1 p hp).ne')) hL
    (fun w hw => congrArg Real.log (hneg w hw).1)
    (fun w hw => congrArg Real.log (hout w hw).1)
  have hFJ := matchJet hs.2.2.2.1 hR.2.2.2.1 hF
    (fun w hw => (hneg w hw).2.1) (fun w hw => (hout w hw).2.1)
  have hFirst : partialV S d.radius (b,seam) = partialV R r (b,seam) := by
    simpa only [Function.iterate_one] using hFJ 1 (by omega)
  have hJ := corner_transportJets N hPJ hLJ hFirst
  exact exteriorMaximalCoverage_of_matchedJets hab hb hW hΛ d hmax hlo hstrip hR hpos hout
    (fun j hj u hu => (hJ u hu).2.1 j hj)
    (fun j hj u hu => (hJ u hu).1 j hj)
    (fun j hj u hu => (hJ u hu).2.2 j hj)

/-- Graph nodes P66-APP and
P:exterior-region-epsilon-proposition#generalized-aux-bootstrap
(P66-CLOSE §6, P66-BOOTSTRAP §0.3).
Identify the full-width bootstrap development with the mixed one.
The two characteristic traces are obtained from the data attainment
of the two developments, including their common corner. -/
theorem exteriorMaximalCoverage_of_rectangleDevelopment
    {a b lo W Λ : ℝ} (hab : a < b) (hb : b < 0) (hW : 0 < W) (hΛ : Λ < 0)
    {c : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b W) (dataM a b W) centerLine c Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d) (hlo : lo < 0)
    (hstrip : (Icc a b ×ˢ Icc lo 0) ⊆ d.domain)
    (hStripPos : ∀ p ∈ Icc a b ×ˢ Icc lo 0, 0 < d.radius p)
    (hL : ContDiffOn ℝ 3 (fun w => Real.log (Ωd (b,w))) (Icc lo W))
    (hF : ContDiffOn ℝ 4 (fun w => rd (b,w)) (Icc lo W))
    (hP : ContDiffOn ℝ 3 (fun w => φd (b,w)) (Icc lo W))
    {X : ℝ → ℝ × ℝ × ℝ}
    (hX : ∀ w ∈ Icc 0 W, X w = (rd (b,w),Real.log (Ωd (b,w)),φd (b,w)))
    (e : BackwardDevelopment 2 Λ (kR a b 0 W) (dataR a b 0 W) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum b
        (fun u => (d.radius (u,0),Real.log (d.lapse (u,0)),d.scalar (u,0))) X p).2.1)
      (fun p => (rectangleDatum b
        (fun u => (d.radius (u,0),Real.log (d.lapse (u,0)),d.scalar (u,0))) X p).1)
      (fun p => (rectangleDatum b
        (fun u => (d.radius (u,0),Real.log (d.lapse (u,0)),d.scalar (u,0))) X p).2.2))
    (he : e.domain = kR a b 0 W)
    (hR : IsDoubleNullSolution 3 Λ (kR a b 0 W) e.lapse e.radius e.scalar) :
    d.domain = kM a b W ∧
    kR a b 0 W ⊆ d.domain ∧ EqOn d.lapse e.lapse (kR a b 0 W) ∧
    EqOn d.radius e.radius (kR a b 0 W) ∧ EqOn d.scalar e.scalar (kR a b 0 W) ∧
    (∀ j ≤ 3, EqOn ((partialV d.domain)^[j] d.scalar)
      ((partialV (kR a b 0 W))^[j] e.scalar) (kR a b 0 W)) ∧
    (∀ j ≤ 3, EqOn ((partialV d.domain)^[j] (fun p => Real.log (d.lapse p)))
      ((partialV (kR a b 0 W))^[j] (fun p => Real.log (e.lapse p))) (kR a b 0 W)) ∧
    (∀ j ≤ 4, EqOn ((partialV d.domain)^[j] d.radius)
      ((partialV (kR a b 0 W))^[j] e.radius) (kR a b 0 W)) ∧
    (∀ j < 3, EqOn (partialU d.domain ((partialV d.domain)^[j] d.scalar))
      (partialU (kR a b 0 W) ((partialV (kR a b 0 W))^[j] e.scalar))
      (kR a b 0 W)) ∧
    EqOn (partialU d.domain d.radius) (partialU (kR a b 0 W) e.radius)
      (kR a b 0 W) := by
  have hout : ∀ w ∈ Icc 0 W, e.lapse (b,w) = Ωd (b,w) ∧
      e.radius (b,w) = rd (b,w) ∧ e.scalar (b,w) = φd (b,w) := by
    intro w hw
    have hD : (b,w) ∈ dataM a b W := Or.inr ⟨rfl,hb.le.trans hw.1,hw.2⟩
    have hΩ : 0 < Ωd (b,w) := d.data.1 hD ▸ d.solution.2.2.2.2.2.1 _ (d.contains hD)
    have hE : (b,w) ∈ dataR a b 0 W := Or.inl ⟨rfl,hw⟩
    simpa [rectangleDatum,hX w hw,Real.exp_log hΩ] using
      And.intro (e.data.1 hE) (And.intro (e.data.2.1 hE) (e.data.2.2 hE))
  have hTrace : ∀ u ∈ Icc a b, d.lapse (u,0) = e.lapse (u,0) ∧
      d.radius (u,0) = e.radius (u,0) ∧ d.scalar (u,0) = e.scalar (u,0) := by
    intro u hu
    by_cases h : u = b
    · subst u
      have hD : (b,0) ∈ dataM a b W := Or.inr ⟨rfl,hb.le,hW.le⟩
      obtain ⟨hΩ,hr,hφ⟩ := hout 0 ⟨le_rfl,hW.le⟩
      exact ⟨(d.data.1 hD).trans hΩ.symm,(d.data.2.1 hD).trans hr.symm,
        (d.data.2.2 hD).trans hφ.symm⟩
    · have hE : (u,0) ∈ dataR a b 0 W := Or.inr ⟨hu,rfl⟩
      have hΩ := d.solution.2.2.2.2.2.1 (u,0) (hstrip ⟨hu,hlo.le,le_rfl⟩)
      have eq : e.lapse (u,0) = d.lapse (u,0) ∧
          e.radius (u,0) = d.radius (u,0) ∧ e.scalar (u,0) = d.scalar (u,0) := by
        simpa [rectangleDatum,h,Real.exp_log hΩ] using
          And.intro (e.data.1 hE) (And.intro (e.data.2.1 hE) (e.data.2.2 hE))
      exact ⟨eq.1.symm,eq.2.1.symm,eq.2.2.symm⟩
  exact exteriorMaximalCoverage_of_attainedData hab hb hW hΛ d hmax hlo hstrip hR
    (fun p hp => e.positive p (he.symm ▸ hp) (by simp)) hout hStripPos hTrace hL hF hP

/-- Graph node P:exterior-region-epsilon-proposition#generalized-aux-bootstrap
(P66-BOOTSTRAP §2, TeX L.2803). The rectangle bootstrap's full C2
pointwise size rows hold with the same constants and with the within
derivatives of the actual mixed development. The rectangle fields
are identified by attained data and maximality. -/
theorem exteriorC2Size_of_rectangleDevelopment
    {a b lo W Λ : ℝ} (hab : a < b) (hb : b < 0) (hW : 0 < W) (hΛ : Λ < 0)
    {c : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b W) (dataM a b W) centerLine c Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d) (hlo : lo < 0)
    (hstrip : (Icc a b ×ˢ Icc lo 0) ⊆ d.domain)
    (hStripPos : ∀ p ∈ Icc a b ×ˢ Icc lo 0, 0 < d.radius p)
    (hL : ContDiffOn ℝ 3 (fun w => Real.log (Ωd (b,w))) (Icc lo W))
    (hF : ContDiffOn ℝ 4 (fun w => rd (b,w)) (Icc lo W))
    (hP : ContDiffOn ℝ 3 (fun w => φd (b,w)) (Icc lo W))
    {X : ℝ → ℝ × ℝ × ℝ}
    (hX : ∀ w ∈ Icc 0 W, X w = (rd (b,w),Real.log (Ωd (b,w)),φd (b,w)))
    (e : BackwardDevelopment 2 Λ (kR a b 0 W) (dataR a b 0 W) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum b
        (fun u => (d.radius (u,0),Real.log (d.lapse (u,0)),d.scalar (u,0))) X p).2.1)
      (fun p => (rectangleDatum b
        (fun u => (d.radius (u,0),Real.log (d.lapse (u,0)),d.scalar (u,0))) X p).1)
      (fun p => (rectangleDatum b
        (fun u => (d.radius (u,0),Real.log (d.lapse (u,0)),d.scalar (u,0))) X p).2.2))
    (he : e.domain = kR a b 0 W)
    (hR : IsDoubleNullSolution 3 Λ (kR a b 0 W) e.lapse e.radius e.scalar)
    {β CH CP : ℝ}
    (hSize :
      let D := kR a b 0 W
      let r := e.radius
      let Ω := e.lapse
      let φ := e.scalar
      ∀ p ∈ D,
      ((2*CH)⁻¹*|p.1|^(β+1) ≤ partialV D r p ∧
        partialV D r p ≤ 2*CH*|p.1|^(β+1)) ∧
      ((2*CH)⁻¹*|p.1| ≤ r p ∧ r p ≤ 2*CH*|p.1|) ∧
      ((2*CH)⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ 2*CH) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ 3 → |((partialV D)^[m] r) p| ≤ CP*|p.1|^((m:ℝ)*β+1)) ∧
      (∀ i ≤ 1, |((partialV D)^[i] r) p-((partialV D)^[i] r) (p.1,0)| ≤
        CP*p.2*|p.1|^(((i:ℝ)+1)*β+1)) ∧
      ((2*CH)⁻¹*|p.1|^(β-1) ≤ Ω p ∧ Ω p ≤ 2*CH*|p.1|^(β-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
        |((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤ CP*|p.1|^((j:ℝ)*β)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] φ) p| ≤ CP*|p.1|^((j:ℝ)*β)) ∧
      |partialU D φ p| ≤ CP*|p.1|⁻¹ ∧
      (∀ i ≤ 1, |partialU D ((partialV D)^[i] φ) p-
          partialU D ((partialV D)^[i] φ) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*β-1)) ∧
      (∀ i ≤ 1, |partialU D ((partialV D)^[i] r) p-
          partialU D ((partialV D)^[i] r) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*β))) :
    d.domain = kM a b W ∧
    kR a b 0 W ⊆ d.domain ∧
    let D := d.domain
    let r := d.radius
    let Ω := d.lapse
    let φ := d.scalar
    ∀ p ∈ kR a b 0 W,
      ((2*CH)⁻¹*|p.1|^(β+1) ≤ partialV D r p ∧
        partialV D r p ≤ 2*CH*|p.1|^(β+1)) ∧
      ((2*CH)⁻¹*|p.1| ≤ r p ∧ r p ≤ 2*CH*|p.1|) ∧
      ((2*CH)⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ 2*CH) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ 3 → |((partialV D)^[m] r) p| ≤ CP*|p.1|^((m:ℝ)*β+1)) ∧
      (∀ i ≤ 1, |((partialV D)^[i] r) p-((partialV D)^[i] r) (p.1,0)| ≤
        CP*p.2*|p.1|^(((i:ℝ)+1)*β+1)) ∧
      ((2*CH)⁻¹*|p.1|^(β-1) ≤ Ω p ∧ Ω p ≤ 2*CH*|p.1|^(β-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
        |((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤ CP*|p.1|^((j:ℝ)*β)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] φ) p| ≤ CP*|p.1|^((j:ℝ)*β)) ∧
      |partialU D φ p| ≤ CP*|p.1|⁻¹ ∧
      (∀ i ≤ 1, |partialU D ((partialV D)^[i] φ) p-
          partialU D ((partialV D)^[i] φ) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*β-1)) ∧
      (∀ i ≤ 1, |partialU D ((partialV D)^[i] r) p-
          partialU D ((partialV D)^[i] r) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*β)) := by
  obtain ⟨hD,hsub,hΩ,hr,_,hφV,hLV,hrV,hφU,hrU⟩ :=
    exteriorMaximalCoverage_of_rectangleDevelopment hab hb hW hΛ d hmax hlo hstrip
      hStripPos hL hF hP hX e he hR
  let R := kR a b 0 W
  have hRu : UniqueDiffOn ℝ R := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW)
  have hrUV (i : ℕ) (hi : i ≤ 1) :
      EqOn (partialU d.domain ((partialV d.domain)^[i] d.radius))
        (partialU R ((partialV R)^[i] e.radius)) R := by
    intro p hp
    have hd : ContDiffOn ℝ 1 ((partialV d.domain)^[i] d.radius) d.domain :=
      Calc.contDiffOn_iterate_partialV d.solution.2.1 i 1
        (d.solution.2.2.2.1.of_le (by exact_mod_cast (show 1+i ≤ 4 by omega)))
    rw [← DoubleNull.partialU_congr (hrV i (by omega)) hp]
    exact (Model2.partialU_subset hsub hRu hp
      (hd.differentiableOn one_ne_zero p (hsub hp))).symm
  have hFirst := hrV 1 (by omega)
  simp only [Function.iterate_one] at hFirst
  have hScalar := hφU 0 (by omega)
  simp only [Function.iterate_zero, id_eq] at hScalar
  refine ⟨hD,hsub,?_⟩
  dsimp only
  intro p hp
  have hp0 : (p.1,0) ∈ R := ⟨hp.1,le_rfl,hW.le⟩
  obtain ⟨hDv,hRr,hDu,hRj,hRi,hO,hLj,hPj,hPu,hPi,hRu'⟩ := hSize p hp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hFirst hp] using hDv
  · simpa only [hr hp] using hRr
  · simpa only [hrU hp] using hDu
  · intro m hm hm'
    rw [hrV m (by omega) hp]
    exact hRj m hm hm'
  · intro i hi
    rw [hrV i (by omega) hp,hrV i (by omega) hp0]
    exact hRi i hi
  · simpa only [hΩ hp] using hO
  · intro j hj hj'
    rw [hLV j (by omega) hp]
    exact hLj j hj hj'
  · intro j hj hj'
    rw [hφV j (by omega) hp]
    exact hPj j hj hj'
  · simpa only [hScalar hp] using hPu
  · intro i hi
    rw [hφU i (by omega) hp,hφU i (by omega) hp0]
    exact hPi i hi
  · intro i hi
    rw [hrUV i hi hp,hrUV i hi hp0]
    exact hRu' i hi

/-- Graph node P:exterior-region-epsilon-proposition#common-rectangle-v-sharp
(EXTE-CLOSE §2). Restrict both solution domains and the inverse outgoing
datum to the existing cutoff. The full-width coverage and the inverse
map from the original cone determine the inclusions uniformly in epsilon. -/
theorem exteriorCommonWidth_of_fullCoverage
    {E : Set ℝ} {a V₀ VSharp : ℝ} {b width : ℝ → ℝ}
    {Dbg : Set (ℝ × ℝ)} {Dε : ℝ → Set (ℝ × ℝ)} {inv : ℝ → ℝ → ℝ}
    (hSharp : 0 < VSharp) (hSharp₀ : VSharp ≤ V₀)
    (hDomainBg : Ico a 0 ×ˢ Icc 0 V₀ ⊆ Dbg)
    (hb : ∀ ε ∈ E, b ε < 0)
    (hMargin : ∀ ε ∈ E, 2 * VSharp ≤ width ε)
    (hFull : ∀ ε ∈ E, kR a (b ε) 0 (width ε) ⊆ Dε ε)
    (hInv : ∀ ε ∈ E, MapsTo (inv ε) (Icc 0 (width ε)) (Icc 0 V₀)) :
    ∀ ε ∈ E,
      kR a (b ε) 0 VSharp ⊆ Dbg ∩ Dε ε ∧
      MapsTo (inv ε) (Icc 0 VSharp) (Icc 0 V₀) := by
  intro ε hε
  have hWidth : VSharp ≤ width ε := by linarith [hMargin ε hε]
  have hSub : Icc 0 VSharp ⊆ Icc 0 (width ε) := Icc_subset_Icc le_rfl hWidth
  refine ⟨?_,fun w hw => hInv ε hε (hSub hw)⟩
  intro q hq
  exact ⟨hDomainBg ⟨⟨hq.1.1,hq.1.2.trans_lt (hb ε hε)⟩,
      Icc_subset_Icc le_rfl hSharp₀ hq.2⟩,hFull ε hε ⟨hq.1,hSub hq.2⟩⟩

end CriticalCollapse.P66ExtA
