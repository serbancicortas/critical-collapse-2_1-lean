module

public import CriticalCollapse.Proofs.CextO2.ScaleLimit
public import CriticalCollapse.Proofs.CextO2.TopBridge
public import CriticalCollapse.Proofs.CextO2.Monotonicity

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt CextO CtxHol ZClass
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-closed: a uniform
Holder bound on all smaller triangles reaches the closed endpoint triangle.
The field is continuous within that endpoint triangle; all smaller-carrier
presentations are identified explicitly. -/
theorem holderSemi_le_of_uniform_truncations {b C β : ℝ}
    {f : ℝ × ℝ → ℝ} {fτ : ℝ → ℝ × ℝ → ℝ}
    (hb : 0 < b) (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hf : ContinuousOn f (rhoTDomain (centreTriangle 0 b)))
    (he : ∀ τ ∈ Ioo 0 b, EqOn (fτ τ) f (rhoTDomain (centreTriangle 0 τ)))
    (hsemi : ∀ τ ∈ Ioo 0 b,
      holderSemi β (rhoTDomain (centreTriangle 0 τ)) (fτ τ) ≤ ENNReal.ofReal C) :
    holderSemi β (rhoTDomain (centreTriangle 0 b)) f ≤ ENNReal.ofReal C := by
  apply holderSemi_le_ofReal
  have hh := holder_bound_of_scaling hb.le hβ hf (fun x hx y hy s hs => by
    have hτ : s*b ∈ Ioo 0 b := ⟨mul_pos hs.1 hb,by nlinarith [hs.2]⟩
    have hxS := smul_mem_truncatedTriangle hs.1.le hx
    have hyS := smul_mem_truncatedTriangle hs.1.le hy
    have hfin := ((hsemi (s*b) hτ).trans_lt ENNReal.ofReal_lt_top).ne
    have hreal : (holderSemi β (rhoTDomain (centreTriangle 0 (s*b))) (fτ (s*b))).toReal ≤ C := by
      simpa only [ENNReal.toReal_ofReal hC] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsemi (s*b) hτ)
    rw [← he (s*b) hτ hxS,← he (s*b) hτ hyS]
    exact (abs_sub_le_holderSemi hfin hxS hyS).trans
      (mul_le_mul_of_nonneg_right hreal (Real.rpow_nonneg (zDist_nonneg _ _) _)))
  intro x hx y hy _
  exact hh x hx y hy

/-- Graph node GT-CT-PERS-L#J-closed: uniform
weighted bounds on smaller triangles reach the endpoint. Simultaneous
scaling preserves admissible pairs, including their non-strict cutoff. -/
theorem weightedSemi_le_of_uniform_truncations {b C α : ℝ}
    {f : ℝ × ℝ → ℝ} {fτ : ℝ → ℝ × ℝ → ℝ}
    (hb : 0 < b) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hf : ContinuousOn f (rhoTDomain (centreTriangle 0 b)))
    (he : ∀ τ ∈ Ioo 0 b, EqOn (fτ τ) f (rhoTDomain (centreTriangle 0 τ)))
    (hsemi : ∀ τ ∈ Ioo 0 b,
      weightedSemi α (rhoTDomain (centreTriangle 0 τ)) (fτ τ) ≤ ENNReal.ofReal C) :
    weightedSemi α (rhoTDomain (centreTriangle 0 b)) f ≤ ENNReal.ofReal C := by
  apply weightedSemi_le_ofReal
  have hh := weighted_bound_of_scaling hb.le hα hf (fun x hx y hy hz hzρ s hs => by
    have hτ : s*b ∈ Ioo 0 b := ⟨mul_pos hs.1 hb,by nlinarith [hs.2]⟩
    have hxS := smul_mem_truncatedTriangle hs.1.le hx
    have hyS := smul_mem_truncatedTriangle hs.1.le hy
    have hfin := ((hsemi (s*b) hτ).trans_lt ENNReal.ofReal_lt_top).ne
    have hreal : (weightedSemi α (rhoTDomain (centreTriangle 0 (s*b))) (fτ (s*b))).toReal ≤ C := by
      simpa only [ENNReal.toReal_ofReal hC] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsemi (s*b) hτ)
    have hzS : 0 < zDist (s • x) (s • y) := by rw [zDist_smul hs.1.le]; exact mul_pos hs.1 hz
    have hzρS : zDist (s • x) (s • y) ≤ (s • x).1/2 := by
      rw [zDist_smul hs.1.le]
      change s*zDist x y ≤ s*x.1/2
      have hh := mul_le_mul_of_nonneg_left hzρ hs.1.le
      nlinarith
    have hw := weighted_le_weightedSemi hfin hxS hyS hzS hzρS
    rw [he (s*b) hτ hxS,he (s*b) hτ hyS] at hw
    exact (show (s*x.1)^(1/2:ℝ)*|f (s • x)-f (s • y)| ≤
      (weightedSemi α (rhoTDomain (centreTriangle 0 (s*b))) (fτ (s*b))).toReal*
        zDist (s • x) (s • y)^α from by simpa only [Prod.smul_fst,smul_eq_mul] using hw).trans
      (mul_le_mul_of_nonneg_right hreal (Real.rpow_nonneg (zDist_nonneg _ _) _)))
  exact hh

/-- Graph node GT-CT-PERS-L#J-closed: uniform
scalar Z bounds on smaller triangles give a finite Z bound at the endpoint.
This qualitative closure suffices before the fixed-step estimate is reapplied. -/
theorem zSemi_le_of_uniform_truncations {b C α : ℝ}
    {f : ℝ × ℝ → ℝ} {fτ : ℝ → ℝ × ℝ → ℝ}
    (hb : 0 < b) (hC : 0 ≤ C) (hα : 1/2 < α)
    (hf : ContinuousOn f (rhoTDomain (centreTriangle 0 b)))
    (he : ∀ τ ∈ Ioo 0 b, EqOn (fτ τ) f (rhoTDomain (centreTriangle 0 τ)))
    (hsemi : ∀ τ ∈ Ioo 0 b,
      zSemi α (rhoTDomain (centreTriangle 0 τ)) (fτ τ) ≤ ENNReal.ofReal C) :
    zSemi α (rhoTDomain (centreTriangle 0 b)) f ≤ ENNReal.ofReal (2*C) := by
  have hh := holderSemi_le_of_uniform_truncations hb hC (by linarith : 0 ≤ α-1/2) hf he
    (fun τ hτ => le_self_add.trans (hsemi τ hτ))
  have hw := weightedSemi_le_of_uniform_truncations hb hC (by linarith : 0 ≤ α) hf he
    (fun τ hτ => le_add_self.trans (hsemi τ hτ))
  calc zSemi α (rhoTDomain (centreTriangle 0 b)) f ≤ ENNReal.ofReal C+ENNReal.ofReal C := add_le_add hh hw
    _ = ENNReal.ofReal (2*C) := by rw [← ENNReal.ofReal_add hC hC]; congr 1; ring

/-- Graph node GT-CT-PERS-L#J-closed (778): every
scalar Z component is bounded by the source topTwo quantity. -/
theorem topTwo_z_component_le {S : Set (ℝ × ℝ)} {ω r φ : ℝ × ℝ → ℝ} {α : ℝ}
    (i : Fin 3) : zSemi α S (secondPartials S φ i) ≤ topTwo α S ω r φ := by
  unfold topTwo
  exact (le_iSup (fun i : Fin 3 => zSemi α S (secondPartials S φ i)) i).trans
    ((le_add_left le_rfl).trans (le_self_add.trans le_self_add))

/-- Graph node GT-CT-PERS-L#J-closed: classical
continuity on a compact carrier supplies the top supremum; finite tracked
seminorms supply precisely the remaining terms of topTwo. -/
theorem topTwo_finite_of_components {S : Set (ℝ × ℝ)} {ω r φ : ℝ × ℝ → ℝ} {α : ℝ}
    (hS : UniqueDiffOn ℝ S) (hcpt : IsCompact S)
    (hω : ContDiffOn ℝ 2 ω S) (hr : ContDiffOn ℝ 3 r S) (hφ : ContDiffOn ℝ 2 φ S)
    (hφsemi : ∀ i : Fin 3, zSemi α S (secondPartials S φ i) < ⊤)
    (hωsemi : ∀ i : Fin 3, holderSemi (α-1/2) S (secondPartials S ω i) < ⊤)
    (hrsemi : ∀ i : Fin 4, holderSemi (α-1/2) S (thirdPartials S r i) < ⊤) :
    topTwo α S ω r φ < ⊤ := by
  have hfφ := ctxHol_derivativeSup_finite hS hcpt 2 hφ
  have hfω := ctxHol_derivativeSup_finite hS hcpt 2 hω
  have hfr := ctxHol_derivativeSup_finite hS hcpt 3 hr
  have hsup : supNorm S (fun p => maxAbsPartials (secondPartials S φ) p+
      maxAbsPartials (secondPartials S ω) p+maxAbsPartials (thirdPartials S r) p) ≤
      derivativeSup 2 S φ+derivativeSup 2 S ω+derivativeSup 3 S r := by
    apply iSup₂_le
    intro p hp
    have hn {n : ℕ} (v : Fin (n+1) → (ℝ × ℝ → ℝ)) : 0 ≤ maxAbsPartials v p :=
      (abs_nonneg (v 0 p)).trans (Finset.le_sup' (fun i => |v i p|) (Finset.mem_univ 0))
    change ENNReal.ofReal |maxAbsPartials (secondPartials S φ) p+
      maxAbsPartials (secondPartials S ω) p+maxAbsPartials (thirdPartials S r) p| ≤ _
    rw [abs_of_nonneg (add_nonneg (add_nonneg (hn _) (hn _)) (hn _))]
    apply (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)).trans
    apply add_le_add (add_le_add ?_ ?_) ?_
    · exact (ofReal_maxAbsPartials_le (fun i => secondPartial_le_wordSize (S := S) (f := φ) p i)).trans
        (le_iSup₂_of_le p hp le_rfl)
    · exact (ofReal_maxAbsPartials_le (fun i => secondPartial_le_wordSize (S := S) (f := ω) p i)).trans
        (le_iSup₂_of_le p hp le_rfl)
    · exact (ofReal_maxAbsPartials_le (fun i => thirdPartial_le_wordSize (S := S) (f := r) p i)).trans
        (le_iSup₂_of_le p hp le_rfl)
  have hsfin := hsup.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hfφ,hfω⟩,hfr⟩)
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨hsfin,lt_top_iff_ne_top.mpr (iSup_ne_top (fun i => (hφsemi i).ne))⟩,
    lt_top_iff_ne_top.mpr (iSup_ne_top (fun i => (hωsemi i).ne))⟩,
    lt_top_iff_ne_top.mpr (iSup_ne_top (fun i => (hrsemi i).ne))⟩

/-- Graph node GT-CT-PERS-L#J-closed, analytic finiteness step
: a uniform topTwo bound before b implies finite topTwo
on the closed triangle at b, for the actual source development. The fixed-step
bound can then be reapplied at b to recover the original constant. -/
theorem gtCtPersL_jClosed_finite {Λ R a b α C : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D) (hb : b ∈ Ioo 0 a)
    (hα : 1/2 < α) (hC : 0 ≤ C)
    (hpre : ∀ τ ∈ Ioo 0 b, topTwo α (rhoTDomain (centreTriangle 0 τ))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) ≤ ENNReal.ofReal C) :
    topTwo α (rhoTDomain (centreTriangle 0 b)) (pullbackRhoT (fun p => Real.log (Ω p)))
      (pullbackRhoT r) (pullbackRhoT φ) < ⊤ := by
  let S := rhoTDomain (centreTriangle 0 b)
  have hUD := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hb.1)
  have hsub : centreTriangle 0 b ⊆ D := fun p hp =>
    (truncatedTriangle_subset_lowerRegion hdev hfill hb.2 hp).2.2.2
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
    apply (zSemi_le_of_uniform_truncations hb.1 hC hα (continuousOn_secondPartials hUD hφ i)
      (fun τ hτ => secondPartials_subset (hQD τ hτ) (hQU τ hτ) hUD hφ i)
      (fun τ hτ => (topTwo_z_component_le i).trans (hpre τ hτ))).trans_lt ENNReal.ofReal_lt_top
  · intro i
    exact (holderSemi_le_of_uniform_truncations hb.1 hC (by linarith : 0 ≤ α-1/2)
      (continuousOn_secondPartials hUD hω i)
      (fun τ hτ => secondPartials_subset (hQD τ hτ) (hQU τ hτ) hUD hω i)
      (fun τ hτ => ((topTwo_holder_components_le (α := α)).2.1 i).trans (hpre τ hτ))).trans_lt ENNReal.ofReal_lt_top
  · intro i
    exact (holderSemi_le_of_uniform_truncations hb.1 hC (by linarith : 0 ≤ α-1/2)
      (continuousOn_thirdPartials hUD hr i)
      (fun τ hτ => thirdPartials_subset (hQD τ hτ) (hQU τ hτ) hUD hr i)
      (fun τ hτ => ((topTwo_holder_components_le (α := α)).2.2 i).trans (hpre τ hτ))).trans_lt ENNReal.ofReal_lt_top

end CriticalCollapse.CextO2
