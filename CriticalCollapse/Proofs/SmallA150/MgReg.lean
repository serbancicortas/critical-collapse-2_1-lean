module

public import CriticalCollapse.Proofs.CentreGauge2.ConeMono
public import CriticalCollapse.Proofs.BpTsc.Trapped
public import CriticalCollapse.Proofs.BpTsc.SegmentCalculus

@[expose] public section
namespace CriticalCollapse.SmallA150
open Set Filter Topology

/-- Graph node MG-REG (WCC2 l.884-887): regular region.
For `Λ < 0`, `φ_d ∈ C³([0,R])`, `ρ₀ ∈ (0,R]` with `𝔪(φ_d,ρ₀) < 1` and ANY development
`(D,Ω²,r,φ)` of `φ_d`, with `δ := 1 - 𝔪(φ_d,ρ₀)`: `0 < δ ≤ 1`, and at every point of
`D_{ρ₀} = D ∩ {v ≤ 2ρ₀}`: `∂_v r > 0`, `∂_u r < 0`, `0 ≤ m ≤ 1 - δ`. -/
theorem mgReg {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hφd : ContDiffOn ℝ 3 φd (Icc 0 R))
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hd : IsDevelopment k Λ R φd D Ω r φ) :
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    0 < δ ∧ δ ≤ 1 ∧ ∀ p ∈ D, p.2 ≤ 2 * ρ₀ →
      0 < partialV D r p ∧ partialU D r p < 0 ∧
      0 ≤ hawkingMass Λ D Ω r p ∧ hawkingMass Λ D Ω r p ≤ 1 - δ := by
  intro δ
  have hR : 0 < R := hd.1
  have hρR : ρ₀ ≤ R := hρ₀.2
  have hD := hd.2.2.2.2.2.1.2.1
  have hmono := (CentreGauge2.mgConeMono_of_neg hΛ hd).2
  have hmassreg := BpTsc.mass_regular hd
  have hdvc := BpTsc.dvRadius_regular hd
  -- data mass at the cone point v
  have hcone : ∀ v ∈ Icc 0 (2 * R), (0, v) ∈ D := fun v hv => hd.2.2.2.2.1 ⟨rfl, hv.1, hv.2⟩
  have hdm : ∀ v ∈ Icc 0 (2 * R), hawkingMass Λ D Ω r (0, v) = Elem.dataMass Λ R φd (v / 2) :=
    fun v hv => (LocPos.mgDataMass hΛ hφd hd hv).2.2
  have hnn : ∀ {p : ℝ × ℝ}, p ∈ D → 0 ≤ hawkingMass Λ D Ω r p :=
    fun hp => BpMon4.gt08_massNonnegative hd hΛ hp
  have h0 : 0 ≤ Elem.dataMass Λ R φd ρ₀ := by
    have hv : 2 * ρ₀ ∈ Icc 0 (2 * R) := ⟨by linarith [hρ₀.1], by linarith⟩
    have := hnn (hcone _ hv)
    rwa [hdm _ hv, show 2 * ρ₀ / 2 = ρ₀ by ring] at this
  refine ⟨by simp only [δ]; linarith, by simp only [δ]; linarith, ?_⟩
  rintro ⟨u, v⟩ hq hv2
  have hdom := hd.2.1 hq
  have hu0 : 0 ≤ u := hdom.1
  have huv : u ≤ v := hdom.2.1
  have hvR : v ≤ 2 * R := hdom.2.2
  have hv0 : 0 ≤ v := hu0.trans huv
  have hvI : v ∈ Icc 0 (2 * R) := ⟨hv0, hvR⟩
  have hseg : ∀ s ∈ Icc 0 u, (s, v) ∈ D := fun s hs =>
    hd.2.2.2.1 (u, v) hq (s, v) ⟨hs.1, hs.2.trans huv, hvR⟩ hs.2 le_rfl
  -- mass on the cone point is at most 1 - δ
  have hbase : hawkingMass Λ D Ω r (0, v) ≤ Elem.dataMass Λ R φd ρ₀ := by
    rw [hdm v hvI]
    exact hmono ⟨by linarith, by linarith⟩ ⟨by linarith [hρ₀.1], hρR⟩ (by linarith)
  have hf0 : partialV D r (0, v) = 1 / 2 := Gt06b.gt06_coneRadiusDerivative hd hvI
  have hfc : ContinuousOn (fun s => partialV D r (s, v)) (Icc 0 u) :=
    (hdvc.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => hseg s hs))
  -- ∂_v r > 0 along the segment (first-zero argument)
  have hpos : ∀ s ∈ Icc 0 u, 0 < partialV D r (s, v) := by
    by_contra hcon
    push Not at hcon
    set Z : Set ℝ := {s | s ∈ Icc 0 u ∧ partialV D r (s, v) ≤ 0} with hZ
    have hZclosed : IsClosed Z :=
      hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hZne : Z.Nonempty := by
      obtain ⟨s, hs, hle⟩ := hcon
      exact ⟨s, hs, hle⟩
    have hZbdd : BddBelow Z := ⟨0, fun s hs => hs.1.1⟩
    have hs1 : sInf Z ∈ Z := hZclosed.csInf_mem hZne hZbdd
    set s1 := sInf Z with hs1def
    have hmin : ∀ s ∈ Z, s1 ≤ s := fun s hs => csInf_le hZbdd hs
    have hs1pos : 0 < s1 := by
      rcases eq_or_lt_of_le hs1.1.1 with h | h
      · exfalso
        have := hs1.2
        rw [← h, hf0] at this
        linarith
      · exact h
    have hpos_before : ∀ s ∈ Ico 0 s1, 0 < partialV D r (s, v) := by
      intro s hs
      by_contra hneg
      exact absurd (hmin s ⟨⟨hs.1, hs.2.le.trans hs1.1.2⟩, not_lt.mp hneg⟩) (not_le.mpr hs.2)
    have hs1I : Icc 0 s1 ⊆ Icc 0 u := Icc_subset_Icc le_rfl hs1.1.2
    have hfs1 : partialV D r (s1, v) = 0 := by
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hs1pos.le (hfc.mono hs1I)
        ⟨hs1.2, by rw [hf0]; norm_num⟩
      have hcZ : c ∈ Z := ⟨hs1I hc, hc0.le⟩
      have : c = s1 := le_antisymm hc.2 (hmin c hcZ)
      rw [← this]; exact hc0
    have hnonneg : ∀ t ∈ Icc 0 s1, 0 ≤ partialV D r (t, v) := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with h | h
      · rw [h, hfs1]
      · exact (hpos_before t ⟨ht.1, h⟩).le
    have hmle := BpTsc.incoming_le hD hmassreg hs1pos.le
      (fun t ht => hseg t (hs1I ht))
      (fun t ht => (BpMon4.gt08_massDerivativeSigns hd hΛ (hseg t (hs1I ht))).2.1
        (hnonneg t ht))
    have hmeq : hawkingMass Λ D Ω r (s1, v) = 1 + |Λ| * r (s1, v) ^ 2 := by
      unfold hawkingMass
      rw [hfs1, abs_of_neg hΛ]
      ring
    have : 1 ≤ hawkingMass Λ D Ω r (s1, v) := by
      rw [hmeq]; nlinarith [sq_nonneg (r (s1, v)), abs_nonneg Λ]
    linarith
  have hu : u ∈ Icc 0 u := ⟨hu0, le_rfl⟩
  refine ⟨hpos u hu, BpMon4.gt08_duRadiusNegative hd hΛ hq, hnn hq, ?_⟩
  have hmle := BpTsc.incoming_le hD hmassreg hu0 hseg
    (fun t ht => (BpMon4.gt08_massDerivativeSigns hd hΛ (hseg t ht)).2.1 (hpos t ht).le)
  change hawkingMass Λ D Ω r (u, v) ≤ 1 - (1 - Elem.dataMass Λ R φd ρ₀)
  linarith

end CriticalCollapse.SmallA150
