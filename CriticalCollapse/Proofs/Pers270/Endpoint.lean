module

public import CriticalCollapse.Proofs.Pers270.Tops

@[expose] public section
namespace CriticalCollapse.Pers270
open Set CentreExt CextO CextO2 BdBondi DoubleNull ZClass Loc4b
open scoped ENNReal

/-- Graph node CTX-PERS-CT, endpoint passage for level one (809): uniform bounds on the strictly smaller triangles control top1
at the endpoint by 4C. Only the source C2/C3 regularity is used. -/
theorem ctxPersCt_topOne_endpoint {Λ R a α C : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hD : centreTriangle 0 a ⊆ D) (ha : 0 < a)
    (hα : 1/2 < α) (hC : 0 ≤ C)
    (hpre : ∀ τ ∈ Ioo 0 a, truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal C) :
    truncatedTopOne α a Ω r φ ≤ ENNReal.ofReal (4*C) := by
  let S := rhoTDomain (centreTriangle 0 a)
  let ω := pullbackRhoT (fun p => Real.log (Ω p))
  let f := pullbackRhoT φ
  let g := pullbackRhoT r
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle ha)
  have hs := hdev.2.2.2.2.2.1
  have hf : ContDiffOn ℝ 2 f S := contDiffOn_pullbackRhoT (hs.2.2.2.2.1.mono hD)
  have hω : ContDiffOn ℝ 2 ω S := contDiffOn_pullbackRhoT
    ((hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).mono hD)
  have hg : ContDiffOn ℝ 2 g S :=
    (contDiffOn_pullbackRhoT (hs.2.2.2.1.mono hD)).of_le (by norm_num)
  have hsub (τ : ℝ) (hτ : τ ∈ Ioo 0 a) : rhoTDomain (centreTriangle 0 τ) ⊆ S :=
    fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans hτ.2.le⟩
  have hU (τ : ℝ) (hτ : τ ∈ Ioo 0 a) := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hτ.1)
  have hc {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F S) (b : Bool) :
      ContinuousOn (pd S b F) S := by
    cases b
    · exact (contDiffOn_partialV (n := 0) (hF.of_le (by norm_num)) hS).continuousOn
    · exact (contDiffOn_partialU (n := 0) (hF.of_le (by norm_num)) hS).continuousOn
  have he {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F S) (b : Bool)
      (τ : ℝ) (hτ : τ ∈ Ioo 0 a) :
      EqOn (pd (rhoTDomain (centreTriangle 0 τ)) b F) (pd S b F)
        (rhoTDomain (centreTriangle 0 τ)) := by
    intro p hp
    cases b
    · exact Model2.partialV_subset (hsub τ hτ) (hU τ hτ) hp
        (hF.differentiableOn (by norm_num) p (hsub τ hτ hp))
    · exact Model2.partialU_subset (hsub τ hτ) (hU τ hτ) hp
        (hF.differentiableOn (by norm_num) p (hsub τ hτ hp))
  have hz (b : Bool) : zSemi α S (pd S b f) ≤ ENNReal.ofReal (2*C) := by
    apply zSemi_le_of_uniform_truncations ha hC hα (hc hf b) (he hf b)
    intro τ hτ
    have hh : max (zSemi α (rhoTDomain (centreTriangle 0 τ)) (partialU _ f))
        (zSemi α (rhoTDomain (centreTriangle 0 τ)) (partialV _ f)) ≤ ENNReal.ofReal C :=
      le_self_add.trans (le_self_add.trans (hpre τ hτ))
    cases b
    · exact (le_max_right _ _).trans hh
    · exact (le_max_left _ _).trans hh
  have hw (b : Bool) : holderSemi (α-1/2) S (pd S b ω) ≤ ENNReal.ofReal C := by
    apply holderSemi_le_of_uniform_truncations ha hC (by linarith only [hα]) (hc hω b) (he hω b)
    intro τ hτ
    have hh : max (holderSemi (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (partialU _ ω))
        (holderSemi (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (partialV _ ω)) ≤ ENNReal.ofReal C :=
      le_add_self.trans (le_self_add.trans (hpre τ hτ))
    cases b
    · exact (le_max_right _ _).trans hh
    · exact (le_max_left _ _).trans hh
  have hr (i : Fin 3) : holderSemi (α-1/2) S (secondPartials S g i) ≤ ENNReal.ofReal C := by
    apply holderSemi_le_of_uniform_truncations ha hC (by linarith only [hα])
      (continuousOn_secondPartials hS hg i)
      (fun τ hτ => secondPartials_subset (hsub τ hτ) (hU τ hτ) hS hg i)
    intro τ hτ
    have hh : max (max (holderSemi (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (secondPartials _ g 0))
        (holderSemi (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (secondPartials _ g 1)))
        (holderSemi (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (secondPartials _ g 2)) ≤ ENNReal.ofReal C :=
      le_add_self.trans (hpre τ hτ)
    fin_cases i
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans hh
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans hh
    · exact (le_max_right _ _).trans hh
  have hφ := max_le (hz true) (hz false)
  have hω' := max_le (hw true) (hw false)
  have hr' := max_le (max_le (hr 0) (hr 1)) (hr 2)
  apply (add_le_add (add_le_add hφ hω') hr').trans
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 2*C) hC,
    ← ENNReal.ofReal_add (by positivity : 0 ≤ 2*C+C) hC]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end CriticalCollapse.Pers270
