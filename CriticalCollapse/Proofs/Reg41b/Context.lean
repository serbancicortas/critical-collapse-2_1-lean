module

public import CriticalCollapse.Proofs.Reg41b.Along
public import CriticalCollapse.Proofs.Reg41b.StripTransport
public import CriticalCollapse.Proofs.Reg41b.LapseU

@[expose] public section

namespace CriticalCollapse.B0

open Set Filter Topology

/-- Graph node B0-REG41, S1/S2:
the strict transport domain is locally the original derivative domain. -/
theorem reg41_localDomain {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    Reg41LocalDomain (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn) := by
  have hsub : reg41Above n Λ uIn ⊆ toUV n '' regionII n Λ uIn := fun p hp =>
    (reg41_region_iff hn hΛ).2 ⟨hp.1, hp.2.1, hp.2.2.1.le, hp.2.2.2⟩
  refine ⟨hsub, ?_, (h.smoothSolution 2 le_rfl).2.1, reg41_subset_closure_interior hn hΛ⟩
  intro p hp
  have ho : {q : ℝ × ℝ | b0VC n Λ q.1 < q.2} ∈ 𝓝 p :=
    (isOpen_lt ((b0VC_continuous n Λ).comp continuous_fst) continuous_snd).mem_nhds hp.2.2.1
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ho] with q hq hqO
  obtain ⟨h1, h2, _, h4⟩ := (reg41_region_iff hn hΛ).1 hq
  exact ⟨h1, h2, hqO, h4⟩

/-- Graph node B0-REG41, S1/S2:
the solution fields and logarithmic lapse are locally smooth on the transport domain. -/
theorem reg41_localSmooth_inputs {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    Reg41LocalSmooth (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn) r ∧
    Reg41LocalSmooth (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn) φ ∧
    Reg41LocalSmooth (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn)
      (fun p => Real.log (Ω2 p)) := by
  have hd := reg41_localDomain hn hΛ h
  refine ⟨?_, ?_, ?_⟩
  · intro k p hp
    exact ((h.smoothSolution (k + 2) (by omega)).2.2.2.1.of_le (by norm_cast; omega)) p (hd.subset hp)
  · intro k p hp
    exact ((h.smoothSolution (k + 2) (by omega)).2.2.2.2.1.of_le (by norm_cast; omega)) p (hd.subset hp)
  · intro k p hp
    exact (((h.smoothSolution (k + 2) (by omega)).2.2.1.log
      fun q hq => ((h.smoothSolution 2 le_rfl).2.2.2.2.2.1 q hq).ne').of_le
        (by norm_cast; omega)) p (hd.subset hp)

/-- Graph node B0-REG41, S1/S2:
a global continuous extension restricts to a local extension on the strip. -/
theorem reg41_localExt_of_ext {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {f : ℝ × ℝ → ℝ}
    (hf : Reg41Ext (toUV n '' regionII n Λ uIn) (coneC0minus uIn) f) :
    Reg41LocalExt (reg41Above n Λ uIn) (reg41Strip n Λ uIn) f := by
  obtain ⟨F, hFc, hFe⟩ := hf
  have hsub : reg41Above n Λ uIn ⊆ toUV n '' regionII n Λ uIn := fun p hp =>
    (reg41_region_iff hn hΛ).2 ⟨hp.1, hp.2.1, hp.2.2.1.le, hp.2.2.2⟩
  refine ⟨F, hFc.mono ?_, hFe.mono hsub⟩
  rw [← reg41_above_union_cone hΛ]
  exact union_subset_union_left _ hsub

/-- Graph node B0-REG41, S1/S2:
a local strip extension supplies the cone values of every globally smooth partial word. -/
theorem reg41_ext_of_localExt {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {f : ℝ × ℝ → ℝ} (hfc : ContinuousOn f (toUV n '' regionII n Λ uIn))
    (hf : Reg41LocalExt (reg41Above n Λ uIn) (reg41Strip n Λ uIn) f) :
    Reg41Ext (toUV n '' regionII n Λ uIn) (coneC0minus uIn) f := by
  obtain ⟨F, hFc, hFe⟩ := hf
  exact reg41_extend_of_strip hn hΛ hfc hFc fun p hp hpVC =>
    hFe ⟨(reg41_R_props hp).1, (reg41_R_props hp).2.1, hpVC, (reg41_R_props hp).2.2⟩

/-- Graph node B0-REG41, S1/S2:
positive radius supplies continuous reciprocal, square-root and reciprocal-square-root fields. -/
theorem reg41_local_radius_algebra {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    Reg41LocalExt (reg41Above n Λ uIn) (reg41Strip n Λ uIn) (fun p => (r p)⁻¹) ∧
    Reg41LocalExt (reg41Above n Λ uIn) (reg41Strip n Λ uIn) (fun p => Real.sqrt (r p)) ∧
    Reg41LocalExt (reg41Above n Λ uIn) (reg41Strip n Λ uIn) (fun p => (Real.sqrt (r p))⁻¹) := by
  obtain ⟨r', _, hrc, hre, _, _⟩ := b0Reg41R0_radius hn hΛ h
  have hsub : reg41Above n Λ uIn ⊆ toUV n '' regionII n Λ uIn :=
    (reg41_localDomain (by omega) hΛ h).subset
  have hsubS : reg41Strip n Λ uIn ⊆ toUV n '' regionII n Λ uIn ∪ coneC0minus uIn := by
    rw [← reg41_above_union_cone hΛ]
    exact union_subset_union_left _ hsub
  have hpos := reg41_radiusExtension_pos_strip (by omega) hΛ h hrc hre
  have hrcS := hrc.mono hsubS
  refine ⟨⟨fun p => (r' p)⁻¹, hrcS.inv₀ (fun p hp => (hpos p hp).ne'), ?_⟩,
    ⟨fun p => Real.sqrt (r' p), hrcS.sqrt, ?_⟩,
    ⟨fun p => (Real.sqrt (r' p))⁻¹, hrcS.sqrt.inv₀
      (fun p hp => (Real.sqrt_pos.2 (hpos p hp)).ne'), ?_⟩⟩
  all_goals intro p hp; simp only [hre (hsub hp)]

end CriticalCollapse.B0
