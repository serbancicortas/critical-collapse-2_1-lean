module

public import CriticalCollapse.Proofs.Skel.BN_10
public import CriticalCollapse.Proofs.Skel.BNC_07
public import CriticalCollapse.Proofs.FrontierBNC.Convergence
public import CriticalCollapse.Proofs.FrontierW75.DirectConvergence
public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology Function BnChainB BnChainD BnChainE Bnc181 Elem

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- The audited BNC-07 interface includes the BN-10 radius margin as a member premise.
Compact convergence on the reference polygon gives eventual radius coverage on the
fixed cone segment and convergence of its closed-interval jets. -/
theorem BNC_07_of_skel (h_BN_10 : CriticalCollapse.Skel.BN_10) :
    CriticalCollapse.Skel.BNC_07 := by
  clear h_BN_10
  intro Λ a rIn hrIn εFam _hFam ε₀ hε₀ J₀ X Ω r φ D K₀minus I R Φ
    μ hμ C hC hFamily εk hSeq _hεlim hCompact L S J ξ d
  let b := X ε₀ - μ / (4 * C)
  let H := rIn + μ / 2
  have hH : 0 < H := by dsimp [H]; positivity
  have hε₀J : ε₀ ∈ J₀ := ⟨by linarith [hε₀.1], by linarith [hε₀.2]⟩
  have hwidth (ε : ℝ) (he : ε ∈ J₀) : a < X ε :=
    (hFamily ε he).1.trans (hFamily ε he).2.1
  have hcone (ε : ℝ) (he : ε ∈ J₀) :
      MapsTo (fun t : ℝ => (a,t)) (I ε) (D ε) :=
    fun _ ht => ⟨le_rfl, (hFamily ε he).1.le, ht.1, ht.2⟩
  have hsol (ε : ℝ) (he : ε ∈ J₀) := (hFamily ε he).2.2.1
  have hR (ε : ℝ) (he : ε ∈ J₀) : ContDiffOn ℝ 4 (R ε) (I ε) :=
    (hsol ε he).2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) (hcone ε he)
  have hΦ (ε : ℝ) (he : ε ∈ J₀) : ContDiffOn ℝ 2 (Φ ε) (I ε) :=
    ((hsol ε he).2.2.2.2.1.of_le (by norm_num)).comp
      (contDiffOn_const.prodMk contDiffOn_id) (hcone ε he)
  have hslope (ε : ℝ) (he : ε ∈ J₀) (t : ℝ) (ht : t ∈ I ε) :
      C⁻¹ ≤ derivWithin (R ε) (I ε) t ∧ |derivWithin (R ε) (I ε) t| ≤ C := by
    have hd : derivWithin (R ε) (I ε) t = partialV (D ε) (r ε) (a,t) := by
      simpa only [iteratedDerivWithin_one, Function.iterate_one] using
        bncdTU_slice_jet (hsol ε he).2.1 (uniqueDiffOn_Icc (hwidth ε he)) a
          (hcone ε he) 1 ((hsol ε he).2.2.2.1.of_le (by norm_num)) t ht
    rw [hd]
    exact (hFamily ε he).2.2.2.2.2 t ht
  have hc : 0 < C⁻¹ := inv_pos.mpr hC
  have hpos (ε : ℝ) (he : ε ∈ J₀) (t : ℝ) (ht : t ∈ I ε) :
      0 < derivWithin (R ε) (I ε) t := hc.trans_le (hslope ε he t ht).1
  have hzero (ε : ℝ) (he : ε ∈ J₀) : R ε a = 0 := (hFamily ε he).2.2.2.1
  have hmargin (ε : ℝ) (he : ε ∈ J₀) : rIn + μ ≤ R ε (X ε) :=
    (hFamily ε he).2.2.2.2.1
  have hchart (ε : ℝ) (he : ε ∈ J₀) :=
    Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
      ⟨a, ⟨le_rfl, (hwidth ε he).le⟩, X ε, ⟨(hwidth ε he).le, le_rfl⟩, (hwidth ε he).ne⟩
      (hR ε he) (by norm_num) (hpos ε he)
  have himage (ε : ℝ) (he : ε ∈ J₀) : R ε '' I ε = Icc 0 (R ε (X ε)) := by
    change R ε '' Icc a (X ε) = _
    rw [(hR ε he).continuousOn.image_Icc_of_monotoneOn (hwidth ε he).le
      (hchart ε he).strictMonoOn.monotoneOn, hzero ε he]
  have hJsub (ε : ℝ) (he : ε ∈ J₀) : J ⊆ R ε '' I ε := by
    rw [himage ε he]
    exact Icc_subset_Icc le_rfl (show H ≤ R ε (X ε) by dsimp [H]; linarith [hmargin ε he])
  have hξreg (ε : ℝ) (he : ε ∈ J₀) : ContDiffOn ℝ 2 (ξ ε) J :=
    ((hchart ε he).contDiffOn_inv.of_le (by norm_num)).mono (hJsub ε he)
  have hξfull (ε : ℝ) (he : ε ∈ J₀) : MapsTo (ξ ε) J (I ε) :=
    fun _ hρ => (hchart ε he).mapsTo_inv (hJsub ε he hρ)
  have hξeq (ε : ℝ) (he : ε ∈ J₀) : ∀ ρ ∈ J, R ε (ξ ε ρ) = ρ :=
    fun _ hρ => (hchart ε he).rightInvOn (hJsub ε he hρ)
  have hform (ε : ℝ) (he : ε ∈ J₀) :=
    bnc07_inverse_jets (hwidth ε he) hH ((hR ε he).of_le (by norm_num))
      (hξreg ε he) (hξfull ε he) (hξeq ε he) (hpos ε he)
  obtain ⟨hab, hbX, hcover⟩ := bnc07_source_segment_bounds (hwidth ε₀ hε₀J) hrIn hμ hC
    ((hR ε₀ hε₀J).of_le (by norm_num)) (hzero ε₀ hε₀J)
    (fun t ht => (hslope ε₀ hε₀J t ht).2) (hmargin ε₀ hε₀J)
  have hb : b ∈ L := ⟨hab.le, le_rfl⟩
  have hS : IsCompact S := isCompact_singleton.prod isCompact_Icc
  have hSK : S ⊆ K₀minus := by
    rintro ⟨u,t⟩ ⟨hu,ht⟩
    have hua : u = a := mem_singleton_iff.mp hu
    subst u
    exact ⟨le_rfl, (hFamily ε₀ hε₀J).1, ht.1, ht.2.trans_lt hbX⟩
  obtain ⟨hSD, _, hRad, hScalar⟩ := hCompact S hS hSK
  have hL₀ : L ⊆ I ε₀ := Icc_subset_Icc le_rfl hbX.le
  have hLk : ∀ᶠ k in atTop, L ⊆ I (εk k) := by
    filter_upwards [hSD] with k hk t ht
    exact ⟨ht.1, (hk (show (a,t) ∈ S from ⟨rfl, ht⟩)).2.2.2⟩
  have htrace {f : ℝ → ℝ × ℝ → ℝ}
      (hf : ∀ ε ∈ J₀, ContDiffOn ℝ 2 (f ε) (D ε))
      (hl : TendstoUniformlyOn (fun k => bnc05Jet (D (εk k)) (f (εk k)))
        (bnc05Jet (D ε₀) (f ε₀)) atTop S) :
      ∀ j ≤ 2, TendstoUniformlyOn
        (fun k => iteratedDerivWithin j (fun t => f (εk k) (a,t)) L)
        (iteratedDerivWithin j (fun t => f ε₀ (a,t)) L) atTop L := by
    have hm : ∀ᶠ k in atTop, ∀ t ∈ L, (a,t) ∈ D (εk k) :=
      hSD.mono fun _ hk _ ht => hk ⟨rfl, ht⟩
    apply bnc07_slice_jet_limit hab (fun k => (hsol (εk k) (hSeq k)).2.1)
      (hsol ε₀ hε₀J).2.1 (fun k => hf _ (hSeq k)) (hf _ hε₀J) hm
      (fun _ ht => hcone ε₀ hε₀J (hL₀ ht))
    intro j hj
    interval_cases j
    · exact bnc05_jet_coordinate_limit hl 0
    · exact bnc05_jet_coordinate_limit hl 2
    · exact bnc05_jet_coordinate_limit hl 6
  have hRlim := htrace (fun ε he => (hsol ε he).2.2.2.1.of_le (by norm_num)) hRad
  have hΦlim := htrace (fun ε he => (hsol ε he).2.2.2.2.1.of_le (by norm_num)) hScalar
  have hRb : Tendsto (fun k => R (εk k) b) atTop (𝓝 (R ε₀ b)) := by
    simpa only [iteratedDerivWithin_zero] using (hRlim 0 (by omega)).tendsto_at hb
  have hcoverk : ∀ᶠ k in atTop, H < R (εk k) b :=
    hRb.eventually (eventually_gt_nhds hcover)
  have hξL (ε : ℝ) (he : ε ∈ J₀) (hL : L ⊆ I ε) (hcovers : H ≤ R ε b) :
      MapsTo (ξ ε) J L := by
    intro ρ hρ
    have hx := hξfull ε he hρ
    refine ⟨hx.1, ?_⟩
    apply ((hchart ε he).strictMonoOn.le_iff_le hx (hL hb)).mp
    rw [hξeq ε he ρ hρ]
    exact hρ.2.trans hcovers
  have hξ₀ := hξL ε₀ hε₀J hL₀ hcover.le
  have hξk : ∀ᶠ k in atTop, MapsTo (ξ (εk k)) J L := by
    filter_upwards [hLk, hcoverk] with k hk hck
    exact hξL _ (hSeq k) hk hck.le
  have hlow (ε : ℝ) (he : ε ∈ J₀) (hL : L ⊆ I ε) (x : ℝ) (hx : x ∈ L) :
      C⁻¹ ≤ derivWithin (R ε) L x := by
    rw [derivWithin_subset hL (uniqueDiffOn_Icc hab x hx)
      ((hR ε he).differentiableOn (by norm_num) _ (hL hx))]
    exact (hslope ε he x (hL hx)).1
  have hlimits {T : ℝ} (hT : 0 < T) (hTJ : Icc 0 T ⊆ J) :=
    bnc07_equal_radius_eventually hab hT hc
      (((hR ε₀ hε₀J).of_le (by norm_num)).mono hL₀) ((hΦ ε₀ hε₀J).mono hL₀)
      ((hξreg ε₀ hε₀J).mono hTJ) (hξ₀.mono hTJ Subset.rfl)
      (fun ρ hρ => hξeq ε₀ hε₀J ρ (hTJ hρ)) (hlow ε₀ hε₀J hL₀)
      (by
        filter_upwards [hLk, hξk] with k hk hξ
        exact ⟨((hR _ (hSeq k)).of_le (by norm_num)).mono hk, (hΦ _ (hSeq k)).mono hk,
          (hξreg _ (hSeq k)).mono hTJ, hξ.mono hTJ Subset.rfl,
          fun ρ hρ => hξeq _ (hSeq k) ρ (hTJ hρ), hlow _ (hSeq k) hk⟩)
      hRlim hΦlim
  refine ⟨hS, hSK, hξ₀, hξk, fun j hj => ⟨hRlim j hj, hΦlim j hj⟩, hform, ?_, ?_⟩
  · exact bnc07_ckNorm_of_uniform_jets hH (fun k => hξreg _ (hSeq k))
      (hξreg _ hε₀J) (hlimits hH Subset.rfl).1
  · have hsub : Icc 0 rIn ⊆ J :=
      Icc_subset_Icc le_rfl (show rIn ≤ H by dsimp [H]; linarith)
    exact (hlimits hrIn hsub).2

end CriticalCollapse.Cond
