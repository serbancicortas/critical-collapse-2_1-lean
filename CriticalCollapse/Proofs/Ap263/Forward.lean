module

public import CriticalCollapse.Proofs.Ap263.Overlap
public import CriticalCollapse.Proofs.Ap263.OpenPasting
public import CriticalCollapse.Proofs.Rho260.GTMain
public import CriticalCollapse.Proofs.YClass.YRestrict

@[expose] public section
namespace CriticalCollapse.Ap263
open Set YClass Rho254

/-- Graph node GT-LE-OPEN ( and corrected node
contract): restrict to rho_c=min(rIn,1) before GT-CT-MAIN and retain exactly
delta=min(v0(Lambda,alpha,M),2rho_c). No existence premise is added. -/
theorem gtLeOpen_corner {Λ α rIn : ℝ} {φd : ℝ → ℝ} (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (hr : 0 < rIn) (hφ : MemY α rIn φd) :
    let ρc := min rIn 1
    let M := yNorm α ρc φd
    let δ := vStar Λ α M ρc
    0 < δ ∧ δ ≤ 2*ρc ∧ δ ≤ 2*rIn ∧
      δ = min (v0 Λ α M) (2*ρc) ∧
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDevelopment 2 Λ (δ/2) φd (domainOfDependence (δ/2)) Ω r φ := by
  intro ρc M δ
  have hρ : 0 < ρc := lt_min hr zero_lt_one
  have hρ1 : ρc ≤ 1 := min_le_right _ _
  have hρR : ρc ≤ rIn := min_le_left _ _
  have hφρ := (memY_restrict hφ hρ hρR).1
  have H := Rho260.gtCtMain Λ α hΛ hα M ρc φd hρ hρ1 hφρ (le_refl _)
  obtain ⟨_,hδ,hδρ,_,_,F,X,_,_,_,_,hsmall,_⟩ := H
  refine ⟨hδ,hδρ,by dsimp only [δ]; linarith,rfl,?_⟩
  have hdom : domainOfDependence (δ/2) = CentreExt.centreTriangle 0 δ := by
    ext p
    simp only [domainOfDependence,CentreExt.centreTriangle,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [hdom]
  exact ⟨_,_,_,hsmall⟩

/-- Graph node GT-LE-OPEN: the corrected
corner-plus-strip construction for the encompassing source Y_alpha class.
The corner restriction, compact radius, fixed trace norm, exact strip width
and relatively open frozen development are all included directly. -/
theorem gtLeOpen_yClass {Λ α rIn : ℝ} {φd : ℝ → ℝ} (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (hr : 0 < rIn) (hφ : MemY α rIn φd) :
    let ρc := min rIn 1
    let M := yNorm α ρc φd
    let δ := vStar Λ α M ρc
    0 < δ ∧ δ ≤ 2*ρc ∧ δ = min (v0 Λ α M) (2*ρc) ∧
      ((δ = 2*rIn ∧ ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDevelopment 2 Λ rIn φd (domainOfDependence rIn) Ω r φ) ∨
      (δ < 2*rIn ∧ ∃ Ωc rc φc : ℝ × ℝ → ℝ,
        IsDevelopment 2 Λ (δ/2) φd (domainOfDependence (δ/2)) Ωc rc φc ∧
        0 < forwardStripRadius δ rc ∧
        2 * forwardStripRadius δ rc =
          min (sInf ((fun u : ℝ => rc (u,δ/2)) '' Icc 0 (δ/4))) (δ/4) ∧
        let η := forwardStripWidth Λ rIn δ φd Ωc rc φc
        0 < η ∧ η ≤ δ/4 ∧
        η = min (δ/4) (Goursat.aStarGT10 |Λ| (forwardStripRadius δ rc) (2*rIn-δ/2)
          (forwardStripNorm rIn δ φd Ωc rc φc)) ∧
        ∃ (X : ℝ × ℝ → ℝ × ℝ × ℝ) (Ω r φ : ℝ × ℝ → ℝ),
          IsDoubleNullSolution 2 Λ (Icc 0 η ×ˢ Icc (δ/2) (2*rIn))
            (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
          (∀ p ∈ Icc 0 η ×ˢ Icc (δ/2) (2*rIn), forwardStripRadius δ rc ≤ (X p).1) ∧
          (∀ v ∈ Icc (δ/2) (2*rIn), X (0,v) = forwardConeDatum rIn φd v) ∧
          (∀ u ∈ Icc 0 η, X (u,δ/2) = cornerTraceDatum δ Ωc rc φc u) ∧
          IsDevelopment 2 Λ rIn φd (cornerStripDomain rIn δ η) Ω r φ ∧
          (EqOn Ω Ωc (domainOfDependence (δ/2)) ∧ EqOn r rc (domainOfDependence (δ/2)) ∧
            EqOn φ φc (domainOfDependence (δ/2))) ∧
          (EqOn Ω (fun p => Real.exp (X p).2.1) (Icc 0 η ×ˢ Icc (δ/2) (2*rIn)) ∧
            EqOn r (fun p => (X p).1) (Icc 0 η ×ˢ Icc (δ/2) (2*rIn)) ∧
            EqOn φ (fun p => (X p).2.2) (Icc 0 η ×ˢ Icc (δ/2) (2*rIn))))) := by
  intro ρc M δ
  obtain ⟨hδ,hδρ,hδR,hdef,Ωc,rc,φc,hc⟩ := gtLeOpen_corner hΛ hα hr hφ
  change IsDevelopment 2 Λ (δ/2) φd (domainOfDependence (δ/2)) Ωc rc φc at hc
  refine ⟨hδ,hδρ,hdef,?_⟩
  rcases lt_or_eq_of_le hδR with hlt | heq
  · obtain ⟨hη,hηδ,X,hX,hpos,hXL,hXB⟩ := gtLeOpen_strip hr hδ hlt hφ.1 hc
    have hr₀ := (gtLeOpen_cornerTrace hδ hc).2.2.2.1
    have hag := gtLeOpen_overlap hr hδ hδR hη hηδ hr₀ hφ.1 hc hX hpos hXL hXB
    have hdata : ∀ v ∈ Icc (δ/2) (2*rIn), (X (0,v)).1 = v/2 ∧
        (X (0,v)).2.2 = φd (v/2) := by
      intro v hv
      rw [hXL v hv]
      exact ⟨rfl,rfl⟩
    obtain ⟨Ω,r,φ,hdev,heC,heS⟩ := gtLeOpen_paste hr hδ hδR hη hηδ hr₀ hc hX hpos hdata hag
    refine Or.inr ⟨hlt,Ωc,rc,φc,hc,hr₀,?_,hη,hηδ,rfl,X,Ω,r,φ,hX,hpos,hXL,hXB,hdev,heC,heS⟩
    unfold forwardStripRadius
    ring
  · have hhalf : δ/2 = rIn := by linarith
    exact Or.inl ⟨heq,Ωc,rc,φc,by simpa only [hhalf] using hc⟩

/-- Graph node GT-LE-OPEN: every C3 cone datum,
or C2,alpha datum with alpha in (1/2,1), gives the corrected relatively open
C2 development. All construction constants are fixed in the source order. -/
theorem gtLeOpen {Λ α rIn : ℝ} {φd : ℝ → ℝ} (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (hr : 0 < rIn)
    (hφ : ContDiffOn ℝ 3 φd (Icc 0 rIn) ∨ MemC2Holder α rIn φd) :
    let ρc := min rIn 1
    let M := yNorm α ρc φd
    let δ := vStar Λ α M ρc
    0 < δ ∧ δ ≤ 2*ρc ∧ δ = min (v0 Λ α M) (2*ρc) ∧
      ((δ = 2*rIn ∧ ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDevelopment 2 Λ rIn φd (domainOfDependence rIn) Ω r φ) ∨
      (δ < 2*rIn ∧ ∃ Ωc rc φc : ℝ × ℝ → ℝ,
        IsDevelopment 2 Λ (δ/2) φd (domainOfDependence (δ/2)) Ωc rc φc ∧
        0 < forwardStripRadius δ rc ∧
        2 * forwardStripRadius δ rc =
          min (sInf ((fun u : ℝ => rc (u,δ/2)) '' Icc 0 (δ/4))) (δ/4) ∧
        let η := forwardStripWidth Λ rIn δ φd Ωc rc φc
        0 < η ∧ η ≤ δ/4 ∧
        η = min (δ/4) (Goursat.aStarGT10 |Λ| (forwardStripRadius δ rc) (2*rIn-δ/2)
          (forwardStripNorm rIn δ φd Ωc rc φc)) ∧
        ∃ (X : ℝ × ℝ → ℝ × ℝ × ℝ) (Ω r φ : ℝ × ℝ → ℝ),
          IsDoubleNullSolution 2 Λ (Icc 0 η ×ˢ Icc (δ/2) (2*rIn))
            (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
          (∀ p ∈ Icc 0 η ×ˢ Icc (δ/2) (2*rIn), forwardStripRadius δ rc ≤ (X p).1) ∧
          (∀ v ∈ Icc (δ/2) (2*rIn), X (0,v) = forwardConeDatum rIn φd v) ∧
          (∀ u ∈ Icc 0 η, X (u,δ/2) = cornerTraceDatum δ Ωc rc φc u) ∧
          IsDevelopment 2 Λ rIn φd (cornerStripDomain rIn δ η) Ω r φ ∧
          (EqOn Ω Ωc (domainOfDependence (δ/2)) ∧ EqOn r rc (domainOfDependence (δ/2)) ∧
            EqOn φ φc (domainOfDependence (δ/2))) ∧
          (EqOn Ω (fun p => Real.exp (X p).2.1) (Icc 0 η ×ˢ Icc (δ/2) (2*rIn)) ∧
            EqOn r (fun p => (X p).1) (Icc 0 η ×ˢ Icc (δ/2) (2*rIn)) ∧
            EqOn φ (fun p => (X p).2.2) (Icc 0 η ×ˢ Icc (δ/2) (2*rIn)))) ) := by
  apply gtLeOpen_yClass hΛ hα hr
  rcases hφ with hφ | hφ
  · exact gtCtY1_c3_mem hφ α hα.2
  · exact (gtCtY1_c2alpha_subset hφ).1

/-- Graph node GT-LE-OPEN, C3 consumer clause:
every C3 datum on every positive finite cone has a relatively open frozen
C2 development. The admissible exponent 3/4 is chosen inside the proof. -/
theorem gtLeOpen_c3_exists {Λ rIn : ℝ} {φd : ℝ → ℝ} (hΛ : Λ < 0)
    (hr : 0 < rIn) (hφ : ContDiffOn ℝ 3 φd (Icc 0 rIn)) :
    ∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ), IsDevelopment 2 Λ rIn φd D Ω r φ := by
  have H := gtLeOpen (α := 3/4) hΛ (by norm_num) hr (Or.inl hφ)
  rcases H with ⟨_,_,_,H⟩
  rcases H with ⟨_,Ω,r,φ,hd⟩ | ⟨_,Ωc,rc,φc,_,_,_,_,_,_,X,Ω,r,φ,_,_,_,_,hd,_⟩
  · exact ⟨_,Ω,r,φ,hd⟩
  · exact ⟨_,Ω,r,φ,hd⟩

end CriticalCollapse.Ap263
