module

public import CriticalCollapse.Proofs.BpChainB.FieldCalculus

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Model2

/--: the source slice maximum X, with
all outgoing partials taken within their original solution domains. -/
noncomputable def localX (u0 uTop : ℝ) (E D : Set (ℝ × ℝ))
    (r0 phi0 rl phil : ℝ × ℝ → ℝ) (v : ℝ) : ℝ :=
  sSup ((fun u => |renormDvPhi D rl phil (u,v) - renormDvPhi E r0 phi0 (u,v)| +
    |partialV D rl (u,v) - partialV E r0 (u,v)|) '' Icc u0 uTop)

/--: the source slice maximum Z, with
its four summands in the order given by the local linearisation proof. -/
noncomputable def localZ (u0 uTop : ℝ) (E D : Set (ℝ × ℝ))
    (O0 r0 phi0 Ol rl phil : ℝ × ℝ → ℝ) (v : ℝ) : ℝ :=
  sSup ((fun u => |rl (u,v) - r0 (u,v)| +
    |renormLapse D Ol rl (u,v) - renormLapse E O0 r0 (u,v)| +
    |partialU D rl (u,v) - partialU E r0 (u,v)| +
    |Real.sqrt (rl (u,v)) * partialU D phil (u,v) -
      Real.sqrt (r0 (u,v)) * partialU E phi0 (u,v)|) '' Icc u0 uTop)

/-- BP-PERT-LOC#gronwall-linearisation, L.601-603: taking the maximum
on a fixed compact incoming interval preserves continuity in height. -/
theorem sliceMaximum_continuous {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun z => sSup ((fun t => f (t,z)) '' Icc a b)) (Icc c d) := by
  let R := Icc a b ×ˢ Icc c d
  let F : C(R,ℝ) := ⟨fun p => f p,hf.domRestrict⟩
  obtain ⟨H,hH⟩ := F.exists_restrict_eq (isCompact_Icc.prod isCompact_Icc).isClosed
  have he : ∀ p ∈ R, H p = f p := by
    intro p hp
    exact congrArg (fun G : C(R,ℝ) => G ⟨p,hp⟩) hH
  have hc : Continuous (fun z => sSup ((fun t => H (t,z)) '' Icc a b)) :=
    isCompact_Icc.continuous_sSup (f := fun z t => H (t,z)) (by fun_prop)
  apply hc.continuousOn.congr
  intro z hz
  apply congrArg sSup
  apply image_congr
  intro t ht
  exact (he (t,z) ⟨ht,hz⟩).symm

/-- BP-PERT-LOC#gronwall-linearisation, L.601-603: the actual X and Z
are continuous, nonnegative and dominate every pointwise summand sum.
This proves the maximum construction; it does not assume any linearisation. -/
theorem bpPertLoc_maxima {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ} {L u0 uTop sigma : ℝ}
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hb : IsDoubleNullSolution 2 (-L) E O0 r0 phi0)
    (hu : u0 ≤ uTop) (hKD : Icc u0 uTop ×ˢ Icc 0 sigma ⊆ D)
    (hKE : Icc u0 uTop ×ˢ Icc 0 sigma ⊆ E)
    (hrvl : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 sigma, partialV D rl q ≠ 0)
    (hrv0 : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 sigma, partialV E r0 q ≠ 0) :
    ContinuousOn (localX u0 uTop E D r0 phi0 rl phil) (Icc 0 sigma) ∧
    ContinuousOn (localZ u0 uTop E D O0 r0 phi0 Ol rl phil) (Icc 0 sigma) ∧
    ∀ v ∈ Icc 0 sigma,
      (0 ≤ localX u0 uTop E D r0 phi0 rl phil v ∧
        0 ≤ localZ u0 uTop E D O0 r0 phi0 Ol rl phil v) ∧
      ∀ u ∈ Icc u0 uTop,
        |renormDvPhi D rl phil (u,v) - renormDvPhi E r0 phi0 (u,v)| +
          |partialV D rl (u,v) - partialV E r0 (u,v)| ≤ localX u0 uTop E D r0 phi0 rl phil v ∧
        |rl (u,v) - r0 (u,v)| + |renormLapse D Ol rl (u,v) - renormLapse E O0 r0 (u,v)| +
          |partialU D rl (u,v) - partialU E r0 (u,v)| +
          |Real.sqrt (rl (u,v)) * partialU D phil (u,v) - Real.sqrt (r0 (u,v)) * partialU E phi0 (u,v)| ≤
            localZ u0 uTop E D O0 r0 phi0 Ol rl phil v := by
  let K := Icc u0 uTop ×ˢ Icc 0 sigma
  let f := fun q : ℝ × ℝ => |renormDvPhi D rl phil q - renormDvPhi E r0 phi0 q| +
    |partialV D rl q - partialV E r0 q|
  let g := fun q : ℝ × ℝ => |rl q - r0 q| + |renormLapse D Ol rl q - renormLapse E O0 r0 q| +
    |partialU D rl q - partialU E r0 q| +
    |Real.sqrt (rl q) * partialU D phil q - Real.sqrt (r0 q) * partialU E phi0 q|
  have hrlC := hl.2.2.2.1.continuousOn.mono hKD
  have hr0C := hb.2.2.2.1.continuousOn.mono hKE
  have hDvl := (DoubleNull.contDiffOn_partialV (n := 1)
    (hl.2.2.2.1.of_le (by norm_num)) hl.2.1).continuousOn.mono hKD
  have hDv0 := (DoubleNull.contDiffOn_partialV (n := 1)
    (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.mono hKE
  have hDul := (DoubleNull.contDiffOn_partialU (n := 1)
    (hl.2.2.2.1.of_le (by norm_num)) hl.2.1).continuousOn.mono hKD
  have hDu0 := (DoubleNull.contDiffOn_partialU (n := 1)
    (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.mono hKE
  have hPl := (DoubleNull.contDiffOn_partialU (n := 1) hl.2.2.2.2.1 hl.2.1).continuousOn.mono hKD
  have hP0 := (DoubleNull.contDiffOn_partialU (n := 1) hb.2.2.2.2.1 hb.2.1).continuousOn.mono hKE
  have hf : ContinuousOn f K := ((theta_continuousOn hl hKD hrvl).sub
    (theta_continuousOn hb hKE hrv0)).abs.add (hDvl.sub hDv0).abs
  have hg : ContinuousOn g K := (((hrlC.sub hr0C).abs.add
    ((gamma_continuousOn hl hKD hrvl).sub (gamma_continuousOn hb hKE hrv0)).abs).add
      (hDul.sub hDu0).abs).add ((hrlC.sqrt.mul hPl).sub (hr0C.sqrt.mul hP0)).abs
  refine ⟨sliceMaximum_continuous hf, sliceMaximum_continuous hg, ?_⟩
  intro v hv
  have hslice : ∀ {h : ℝ × ℝ → ℝ}, ContinuousOn h K →
      ∀ u ∈ Icc u0 uTop, h (u,v) ≤ sSup ((fun t => h (t,v)) '' Icc u0 uTop) := by
    intro h hc u hu
    apply le_csSup (isCompact_Icc.bddAbove_image (hc.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,hv⟩)))
    exact mem_image_of_mem _ hu
  have hfx : ∀ u ∈ Icc u0 uTop, f (u,v) ≤ localX u0 uTop E D r0 phi0 rl phil v := hslice hf
  have hgz : ∀ u ∈ Icc u0 uTop, g (u,v) ≤ localZ u0 uTop E D O0 r0 phi0 Ol rl phil v := hslice hg
  have hf0 : 0 ≤ f (u0,v) := by dsimp [f]; positivity
  have hg0 : 0 ≤ g (u0,v) := by dsimp [g]; positivity
  exact ⟨⟨hf0.trans (hfx u0 ⟨le_rfl,hu⟩), hg0.trans (hgz u0 ⟨le_rfl,hu⟩)⟩,
    fun u hu => ⟨hfx u hu,hgz u hu⟩⟩

end CriticalCollapse.BpChainB
