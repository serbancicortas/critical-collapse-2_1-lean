module

public import CriticalCollapse.Proofs.Pers259.JClosed
public import CriticalCollapse.Proofs.CextO2.OldSup

@[expose] public section
namespace CriticalCollapse.Pers259
open Set CentreExt CextO CextO2 ZClass
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-closed, closed setting:
a uniform bound on strictly smaller triangles gives finite top₂ on the endpoint triangle,
including the P-closed endpoint a itself. All derivatives are within their actual carriers. -/
theorem gtCtPersL_closedEndpoint_finite {Λ R b α C : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hsub : centreTriangle 0 b ⊆ D) (hb : 0 < b)
    (hα : 1/2 < α) (hC : 0 ≤ C)
    (hpre : ∀ τ ∈ Ioo 0 b, topTwo α (rhoTDomain (centreTriangle 0 τ))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) ≤ ENNReal.ofReal C) :
    topTwo α (rhoTDomain (centreTriangle 0 b)) (pullbackRhoT (fun p => Real.log (Ω p)))
      (pullbackRhoT r) (pullbackRhoT φ) < ⊤ := by
  let S := rhoTDomain (centreTriangle 0 b)
  have hUD := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hb)
  have hs := hdev.2.2.2.2.2.1
  have hω : ContDiffOn ℝ 2 (pullbackRhoT (fun p => Real.log (Ω p))) S :=
    contDiffOn_pullbackRhoT ((hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).mono hsub)
  have hr : ContDiffOn ℝ 3 (pullbackRhoT r) S := contDiffOn_pullbackRhoT (hs.2.2.2.1.mono hsub)
  have hφ : ContDiffOn ℝ 2 (pullbackRhoT φ) S := contDiffOn_pullbackRhoT (hs.2.2.2.2.1.mono hsub)
  have hcpt : IsCompact S := by
    change IsCompact (rhoTDomain (centreTriangle 0 b))
    rw [rhoTDomain_centreTriangle]
    exact isCompact_sidewaysTriangle 0 b
  have hQD (τ : ℝ) (hτ : τ ∈ Ioo 0 b) : rhoTDomain (centreTriangle 0 τ) ⊆ S :=
    fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans hτ.2.le⟩
  have hQU (τ : ℝ) (hτ : τ ∈ Ioo 0 b) := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hτ.1)
  apply topTwo_finite_of_components hUD hcpt hω hr hφ
  · intro i
    apply (zSemi_le_of_uniform_truncations hb hC hα (continuousOn_secondPartials hUD hφ i)
      (fun τ hτ => secondPartials_subset (hQD τ hτ) (hQU τ hτ) hUD hφ i)
      (fun τ hτ => (topTwo_z_component_le i).trans (hpre τ hτ))).trans_lt ENNReal.ofReal_lt_top
  · intro i
    exact (holderSemi_le_of_uniform_truncations hb hC (by linarith : 0 ≤ α-1/2)
      (continuousOn_secondPartials hUD hω i)
      (fun τ hτ => secondPartials_subset (hQD τ hτ) (hQU τ hτ) hUD hω i)
      (fun τ hτ => ((topTwo_holder_components_le (α := α)).2.1 i).trans (hpre τ hτ))).trans_lt ENNReal.ofReal_lt_top
  · intro i
    exact (holderSemi_le_of_uniform_truncations hb hC (by linarith : 0 ≤ α-1/2)
      (continuousOn_thirdPartials hUD hr i)
      (fun τ hτ => thirdPartials_subset (hQD τ hτ) (hQU τ hτ) hUD hr i)
      (fun τ hτ => ((topTwo_holder_components_le (α := α)).2.2 i).trans (hpre τ hτ))).trans_lt ENNReal.ofReal_lt_top


/-- Graph node GT-CT-PERS-L#J-closed: uniform point
bounds on all truncations pass to the closed endpoint, with the actual derivative presentations. -/
theorem supNorm_le_of_uniform_truncations {b C : ℝ}
    {f : ℝ × ℝ → ℝ} {fτ : ℝ → ℝ × ℝ → ℝ} (hb : 0 < b)
    (hf : ContinuousOn f (rhoTDomain (centreTriangle 0 b)))
    (he : ∀ τ ∈ Ioo 0 b, EqOn (fτ τ) f (rhoTDomain (centreTriangle 0 τ)))
    (hbound : ∀ τ ∈ Ioo 0 b, ∀ x ∈ rhoTDomain (centreTriangle 0 τ), |fτ τ x| ≤ C) :
    supNorm (rhoTDomain (centreTriangle 0 b)) f ≤ ENNReal.ofReal C := by
  apply supNorm_le_ofReal
  apply abs_bound_of_scaling hb.le hf
  intro x hx s hs
  have hτ : s*b ∈ Ioo 0 b := ⟨mul_pos hs.1 hb,by nlinarith only [hs.2,hb]⟩
  have hxS := smul_mem_truncatedTriangle hs.1.le hx
  rw [← he (s*b) hτ hxS]
  exact hbound (s*b) hτ _ hxS

/-- Graph node GT-CT-PERS-L#J-closed, quantitative endpoint intermediate
: a uniform top₂ cap C on all strict truncations yields the explicit
cap 7C on the closed endpoint triangle. The loss is harmless when choosing the final
source persistence constant, and no endpoint top-order finiteness is assumed. -/
theorem gtCtPersL_closedEndpoint_bound {Λ R b α C : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hsub : centreTriangle 0 b ⊆ D)
    (hb : 0 < b) (hα : 1/2 < α) (hC : 0 ≤ C)
    (hpre : ∀ τ ∈ Ioo 0 b, truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C) :
    truncatedTopTwo α b Ω r φ ≤ ENNReal.ofReal (7*C) := by
  let S := rhoTDomain (centreTriangle 0 b)
  have hUD := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hb)
  have hs := hdev.2.2.2.2.2.1
  have hω : ContDiffOn ℝ 2 (pullbackRhoT (fun p => Real.log (Ω p))) S :=
    contDiffOn_pullbackRhoT ((hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).mono hsub)
  have hr : ContDiffOn ℝ 3 (pullbackRhoT r) S := contDiffOn_pullbackRhoT (hs.2.2.2.1.mono hsub)
  have hφ : ContDiffOn ℝ 2 (pullbackRhoT φ) S := contDiffOn_pullbackRhoT (hs.2.2.2.2.1.mono hsub)
  have hQD (τ : ℝ) (hτ : τ ∈ Ioo 0 b) : rhoTDomain (centreTriangle 0 τ) ⊆ S :=
    fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans hτ.2.le⟩
  have hQU (τ : ℝ) (hτ : τ ∈ Ioo 0 b) := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hτ.1)
  have hφS (i : Fin 3) : supNorm S (secondPartials S (pullbackRhoT φ) i) ≤ ENNReal.ofReal C :=
    supNorm_le_of_uniform_truncations hb (continuousOn_secondPartials hUD hφ i)
      (fun τ hτ => secondPartials_subset (hQD τ hτ) (hQU τ hτ) hUD hφ i)
      (fun τ hτ x hx => (topTwo_point_abs_bounds hC (hpre τ hτ) hx).1 i)
  have hωS (i : Fin 3) : supNorm S (secondPartials S (pullbackRhoT (fun p => Real.log (Ω p))) i) ≤ ENNReal.ofReal C :=
    supNorm_le_of_uniform_truncations hb (continuousOn_secondPartials hUD hω i)
      (fun τ hτ => secondPartials_subset (hQD τ hτ) (hQU τ hτ) hUD hω i)
      (fun τ hτ x hx => (topTwo_point_abs_bounds hC (hpre τ hτ) hx).2.1 i)
  have hrS (i : Fin 4) : supNorm S (thirdPartials S (pullbackRhoT r) i) ≤ ENNReal.ofReal C :=
    supNorm_le_of_uniform_truncations hb (continuousOn_thirdPartials hUD hr i)
      (fun τ hτ => thirdPartials_subset (hQD τ hτ) (hQU τ hτ) hUD hr i)
      (fun τ hτ x hx => (topTwo_point_abs_bounds hC (hpre τ hτ) hx).2.2 i)
  have hsup : supNorm S (fun p => maxAbsPartials (secondPartials S (pullbackRhoT φ)) p+
      maxAbsPartials (secondPartials S (pullbackRhoT (fun p => Real.log (Ω p)))) p+
      maxAbsPartials (thirdPartials S (pullbackRhoT r)) p) ≤ ENNReal.ofReal (3*C) := by
    apply supNorm_le_ofReal
    intro p hp
    have hmax {n : ℕ} (v : Fin (n+1) → (ℝ × ℝ → ℝ)) (hv : ∀ i, supNorm S (v i) ≤ ENNReal.ofReal C) :
        0 ≤ maxAbsPartials v p ∧ maxAbsPartials v p ≤ C := by
      refine ⟨(abs_nonneg (v 0 p)).trans (Finset.le_sup' (fun i => |v i p|) (Finset.mem_univ 0)),?_⟩
      apply Finset.sup'_le
      intro i _
      exact (ENNReal.ofReal_le_ofReal_iff hC).mp ((le_iSup₂_of_le p hp le_rfl).trans (hv i))
    have h1 := hmax _ hφS
    have h2 := hmax _ hωS
    have h3 := hmax _ hrS
    rw [abs_of_nonneg (by linarith only [h1.1,h2.1,h3.1])]
    linarith only [h1.2,h2.2,h3.2]
  have hφH : (⨆ i : Fin 3, zSemi α S (secondPartials S (pullbackRhoT φ) i)) ≤ ENNReal.ofReal (2*C) := by
    apply iSup_le
    intro i
    exact zSemi_le_of_uniform_truncations hb hC hα (continuousOn_secondPartials hUD hφ i)
      (fun τ hτ => secondPartials_subset (hQD τ hτ) (hQU τ hτ) hUD hφ i)
      (fun τ hτ => (topTwo_z_component_le i).trans (hpre τ hτ))
  have hωH : (⨆ i : Fin 3, holderSemi (α-1/2) S
      (secondPartials S (pullbackRhoT (fun p => Real.log (Ω p))) i)) ≤ ENNReal.ofReal C := by
    apply iSup_le
    intro i
    exact holderSemi_le_of_uniform_truncations hb hC (by linarith only [hα])
      (continuousOn_secondPartials hUD hω i)
      (fun τ hτ => secondPartials_subset (hQD τ hτ) (hQU τ hτ) hUD hω i)
      (fun τ hτ => ((topTwo_holder_components_le (α := α)).2.1 i).trans (hpre τ hτ))
  have hrH : (⨆ i : Fin 4, holderSemi (α-1/2) S (thirdPartials S (pullbackRhoT r) i)) ≤ ENNReal.ofReal C := by
    apply iSup_le
    intro i
    exact holderSemi_le_of_uniform_truncations hb hC (by linarith only [hα])
      (continuousOn_thirdPartials hUD hr i)
      (fun τ hτ => thirdPartials_subset (hQD τ hτ) (hQU τ hτ) hUD hr i)
      (fun τ hτ => ((topTwo_holder_components_le (α := α)).2.2 i).trans (hpre τ hτ))
  apply (add_le_add (add_le_add (add_le_add hsup hφH) hωH) hrH).trans
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 3*C) (by positivity : 0 ≤ 2*C),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ 3*C+2*C) hC,
    ← ENNReal.ofReal_add (by positivity : 0 ≤ 3*C+2*C+C) hC]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end CriticalCollapse.Pers259
