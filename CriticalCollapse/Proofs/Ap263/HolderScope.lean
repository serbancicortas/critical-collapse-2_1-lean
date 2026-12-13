module

public import CriticalCollapse.Proofs.Ap263.Forward

@[expose] public section
namespace CriticalCollapse.Ap263
open Set YClass Rho254

/-- Graph node GT-LE-OPEN (exponent-scope note):
on a compact interval a C2,alpha datum is C2,beta for every beta<=alpha.
The proof uses within-interval second derivatives and a finite diameter bound. -/
theorem gtLeOpen_holderExponent {α β rIn : ℝ} {f : ℝ → ℝ}
    (hβα : β ≤ α) (hf : MemC2Holder α rIn f) : MemC2Holder β rIn f := by
  refine ⟨hf.1,?_⟩
  obtain ⟨C,hC⟩ := hf.2
  let F := iteratedDerivWithin 2 f (Icc 0 rIn)
  refine ⟨max C 0 * (max rIn 1) ^ (α-β),?_⟩
  rintro z ⟨x,hx,y,hy,hxy,rfl⟩
  have hd : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hdR : |x-y| ≤ rIn := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hy.1,hx.2]⟩
  have hp : |x-y| ^ (α-β) ≤ (max rIn 1) ^ (α-β) :=
    Real.rpow_le_rpow hd.le (hdR.trans (le_max_left _ _)) (sub_nonneg.mpr hβα)
  have hq : |F x-F y| / |x-y|^α ≤ max C 0 :=
    (hC ⟨x,hx,y,hy,hxy,rfl⟩).trans (le_max_left _ _)
  have he : |F x-F y| / |x-y|^β = (|F x-F y| / |x-y|^α) * |x-y|^(α-β) := by
    rw [Real.rpow_sub hd α β]
    field_simp [(Real.rpow_pos_of_pos hd α).ne',(Real.rpow_pos_of_pos hd β).ne']
  change |F x-F y| / |x-y|^β ≤ _
  rw [he]
  exact mul_le_mul hq hp (Real.rpow_nonneg hd.le _) (le_max_right _ _)

/-- Graph node GT-LE-OPEN: the complete
construction for every source Holder exponent alpha>1/2, including alpha>=1.
As the source specifies for those exponents, use an admissible lower exponent;
here beta=min(alpha,3/4). The corner and strip constants and the full gluing
conclusion are stated directly, with no added datum hypothesis. -/
theorem gtLeOpen_holder {Λ α rIn : ℝ} {φd : ℝ → ℝ} (hΛ : Λ < 0)
    (hα : 1/2 < α) (hr : 0 < rIn) (hφ : MemC2Holder α rIn φd) :
    let β := min α (3/4)
    let ρc := min rIn 1
    let M := yNorm β ρc φd
    let δ := vStar Λ β M ρc
    0 < δ ∧ δ ≤ 2*ρc ∧ δ = min (v0 Λ β M) (2*ρc) ∧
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
  intro β
  apply gtLeOpen (α := β) hΛ ⟨lt_min hα (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩ hr
  exact Or.inr (gtLeOpen_holderExponent (min_le_left _ _) hφ)

/-- Graph node GT-LE-OPEN, Holder consumer clause:
all source C2,alpha data with alpha>1/2 have a relatively open frozen C2
development, with no upper bound on the supplied Holder exponent. -/
theorem gtLeOpen_holder_exists {Λ α rIn : ℝ} {φd : ℝ → ℝ} (hΛ : Λ < 0)
    (hα : 1/2 < α) (hr : 0 < rIn) (hφ : MemC2Holder α rIn φd) :
    ∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ), IsDevelopment 2 Λ rIn φd D Ω r φ := by
  have H := gtLeOpen_holder hΛ hα hr hφ
  rcases H with ⟨_,_,_,H⟩
  rcases H with ⟨_,Ω,r,φ,hd⟩ | ⟨_,Ωc,rc,φc,_,_,_,_,_,_,X,Ω,r,φ,_,_,_,_,hd,_⟩
  · exact ⟨_,Ω,r,φ,hd⟩
  · exact ⟨_,Ω,r,φ,hd⟩

end CriticalCollapse.Ap263
