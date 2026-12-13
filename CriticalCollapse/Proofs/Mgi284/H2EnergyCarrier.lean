module

public import CriticalCollapse.Proofs.Mgh2292.EnergyIdentity

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set MeasureTheory

/-- The source slice-plus-generator-flux energy (WCC2 l1230–1236). U is the Bondi domain, w=∂uφ, gb=γbar, s0=uB(u0),
and rad(s,label) is the landed generatorRadius. Derivatives are within U. -/
noncomputable def mgH2TruncationEnergy (U : Set (ℝ × ℝ)) (w gb : ℝ × ℝ → ℝ)
    (s0 : ℝ) (rad : ℝ → ℝ → ℝ) (s label : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..rad s label, y * partialV U w (s,y) ^ 2) +
    ∫ t in s0..s, 2 * rad t label * Mgp282.nullDerivative U gb w (t,rad t label) ^ 2

/-- The squared source sup-energy E² on a family K of admissible
(time,generator-label) pairs (WCC2 l1236).
K records the subtruncations contained in the chosen truncation. -/
noncomputable def mgH2SupEnergySq (U : Set (ℝ × ℝ)) (w gb : ℝ × ℝ → ℝ)
    (s0 : ℝ) (rad : ℝ → ℝ → ℝ) (K : Set (ℝ × ℝ)) : ℝ :=
  sSup ((fun p => mgH2TruncationEnergy U w gb s0 rad p.1 p.2) '' K)

/-- Graph node `MG-H2#absorption`: source
truncation energies are nonnegative, including a zero-radius final slice. -/
theorem mgH2TruncationEnergy_nonneg {U : Set (ℝ × ℝ)} {w gb : ℝ × ℝ → ℝ}
    {s0 s label : ℝ} {rad : ℝ → ℝ → ℝ} (hs : s0 ≤ s)
    (hr : ∀ t ∈ Icc s0 s, 0 ≤ rad t label) :
    0 ≤ mgH2TruncationEnergy U w gb s0 rad s label := by
  apply add_nonneg
  · exact intervalIntegral.integral_nonneg (hr s ⟨hs,le_rfl⟩)
      (fun y hy => mul_nonneg hy.1 (sq_nonneg _))
  · exact intervalIntegral.integral_nonneg hs
      (fun t ht => mul_nonneg (mul_nonneg (by norm_num) (hr t ht)) (sq_nonneg _))

/-- Graph node `MG-H2#absorption`: domain
monotonicity of the actual source sup-energy carrier follows from inclusion
of the subtruncation families. Boundedness is precisely the finite-energy
source premise; no coefficient estimate is assumed here. -/
theorem mgH2SupEnergySq_mono {U : Set (ℝ × ℝ)} {w gb : ℝ × ℝ → ℝ}
    {s0 : ℝ} {rad : ℝ → ℝ → ℝ} {K1 K2 : Set (ℝ × ℝ)}
    (hK : K1 ⊆ K2) (hne : K1.Nonempty)
    (hfin : BddAbove ((fun p => mgH2TruncationEnergy U w gb s0 rad p.1 p.2) '' K2)) :
    mgH2SupEnergySq U w gb s0 rad K1 ≤ mgH2SupEnergySq U w gb s0 rad K2 := by
  apply csSup_le (hne.image _)
  rintro _ ⟨p,hp,rfl⟩
  exact le_csSup hfin ⟨p,hK hp,rfl⟩

/-- Graph node `MG-H2#absorption`: continuity on
compact truncation families supplies the boundedness needed by the real supremum.
Verifying this continuity for the model generator family remains a separate step. -/
theorem mgH2SupEnergySq_bddAbove {U : Set (ℝ × ℝ)} {w gb : ℝ × ℝ → ℝ}
    {s0 : ℝ} {rad : ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hc : ContinuousOn (fun p => mgH2TruncationEnergy U w gb s0 rad p.1 p.2) K) :
    BddAbove ((fun p => mgH2TruncationEnergy U w gb s0 rad p.1 p.2) '' K) :=
  (hK.image_of_continuousOn hc).bddAbove

/-- The source subtruncation family in (time,label) order (WCC2 l1230–1236): labels in [0,r0], time in [s0,s1],
and no generator evaluated beyond its centre-arrival time. -/
def mgH2TruncationFamily (s0 s1 r0 : ℝ) (arrival : ℝ → ℝ) : Set (ℝ × ℝ) :=
  (Icc s0 s1 ×ˢ Icc 0 r0) ∩ {p | p.1 ≤ arrival p.2}

/-- Graph node `MG-H2#absorption`: source
subtruncation families grow when the final time and outer label grow. -/
theorem mgH2TruncationFamily_mono {s0 s1 s2 r0 r1 : ℝ} {arrival : ℝ → ℝ}
    (hs : s1 ≤ s2) (hr : r0 ≤ r1) :
    mgH2TruncationFamily s0 s1 r0 arrival ⊆ mgH2TruncationFamily s0 s2 r1 arrival := by
  rintro p ⟨⟨hp1,hp2⟩,he⟩
  exact ⟨⟨⟨hp1.1,hp1.2.trans hs⟩,⟨hp2.1,hp2.2.trans hr⟩⟩,he⟩

/-- Graph node `MG-H2#absorption`: the initial
centre pair belongs to every nonempty source truncation family. -/
theorem mgH2TruncationFamily_nonempty {s0 s1 r0 : ℝ} {arrival : ℝ → ℝ}
    (hs : s0 ≤ s1) (hr : 0 ≤ r0) (ha : s0 ≤ arrival 0) :
    (mgH2TruncationFamily s0 s1 r0 arrival).Nonempty :=
  ⟨(s0,0),⟨⟨⟨le_rfl,hs⟩,⟨le_rfl,hr⟩⟩,ha⟩⟩

/-- Graph node `MG-H2#absorption`: continuous
centre-arrival times make the closed family of subtruncations compact. -/
theorem mgH2TruncationFamily_compact {s0 s1 r0 : ℝ} {arrival : ℝ → ℝ}
    (ha : ContinuousOn arrival (Icc 0 r0)) :
    IsCompact (mgH2TruncationFamily s0 s1 r0 arrival) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => arrival p.2 - p.1) (Icc s0 s1 ×ˢ Icc 0 r0) :=
    (ha.comp continuousOn_snd (fun _ hp => hp.2)).sub continuousOn_fst
  have hclosed : IsClosed (mgH2TruncationFamily s0 s1 r0 arrival) := by
    have hh := hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Ici (a := (0 : ℝ)))
    convert hh using 1
    ext p
    simp [mgH2TruncationFamily,sub_nonneg]
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed inter_subset_left

/-- Graph node `MG-H2#absorption`: compactness of
the actual model subtruncation family, using the landed centre-arrival provider. -/
theorem mgH2TruncationFamily_compact_model {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a u0 s1 r0 : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : Mg155.deltaP a ⊆ D) (hv : ∀ p ∈ Mg155.deltaP a, 0 < partialV D r p)
    (hu : u0 ∈ Ico 0 a) (hr : r0 ≤ r (u0,a)) :
    IsCompact (mgH2TruncationFamily (Mg155.uB D r u0) s1 r0
      (Mgv242.generatorEndTime D r u0 a)) := by
  apply mgH2TruncationFamily_compact
  exact (Mgv242.endTime_continuousOn hd hΛ hDp hv hu).mono (Icc_subset_Icc_right hr)

end CriticalCollapse.Mgi284
