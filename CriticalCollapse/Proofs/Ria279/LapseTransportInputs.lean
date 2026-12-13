module

public import CriticalCollapse.Proofs.Ria279.LapseTriangleWeights
public import CriticalCollapse.Proofs.Ria279.LapseForcingRegularity
public import CriticalCollapse.Proofs.Ria279.C2TransportSource

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Rij276

/-- Graph node RIB-LAPSE2, log-lapse regularity (RI-GAPS-B L173–179):
the logarithmic error is C2 on the source domain. -/
theorem ribLapse2_logRegularity {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ) (hD0 : D ⊆ D0) :
    ContDiffOn ℝ 2 (logLapseError Ω c) D := by
  have hG := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hD0 hs.2.1
  exact (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).sub
    (hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne'))

/-- Graph node RIB-LAPSE2, B20a (RI-GAPS-B L173–180): the source
B19 and centre inputs imply both B20a forms by rectangle transport and
continuity, with no C3 lapse assumption. -/
theorem ribLapse2_B20a_of_inputs {D : Set (ℝ × ℝ)} {Λ c d Q : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) (hφ3 : ContDiffOn ℝ 3 φ D) (hd : 0 ≤ d) (hQ : 0 ≤ Q)
    (h19 : ∀ p ∈ D, |partialV D (partialU D (partialV D (logLapseError Ω c))) p| ≤ Q*|p.1|^d*|p.2|^(-d-1))
    (hz : ∀ t, (t,t) ∈ D → partialV D (partialV D (logLapseError Ω c)) (t,t) = -Λ/2)
    (hr : ∀ p ∈ D, 0 ≤ r p) (hgap : ∀ p ∈ D, p.2-p.1 ≤ 4*r p)
    (hRU : ∀ p ∈ D, r p ≤ |p.1|)
    (htri : ∀ p ∈ D, centreTriangle p.1 p.2 ⊆ D) :
    ∀ p ∈ D,
      |partialV D (partialV D (logLapseError Ω c)) p+Λ/2| ≤ 4*Q*r p*(|p.1|^d*|p.2|^(-d-1)) ∧
      |partialV D (partialV D (logLapseError Ω c)) p+Λ/2| ≤ 4*Q*(|p.1|/|p.2|)^(d+1) := by
  have hL := contDiffOn_partialV (n := 1) (ribLapse2_logRegularity (c := c) hs hD0) hs.2.1
  have hQr := ribLapse2_forcingRegularity (c := c) hs hD0 hφ3
  intro p hp
  have hv := (hD0 hp).2
  have hu : p.1 < 0 := (hD0 hp).1.trans_lt hv
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hR := hr p hp
  have hw : 0 ≤ |p.1|^d*|p.2|^(-d-1) := by positivity
  have hstrong : |partialV D (partialV D (logLapseError Ω c)) p+Λ/2| ≤ 4*Q*r p*(|p.1|^d*|p.2|^(-d-1)) := by
    by_cases hdg : p.1 = p.2
    · have eq : p = (p.2,p.2) := Prod.ext hdg rfl
      have hz0 : partialV D (partialV D (logLapseError Ω c)) p = -Λ/2 := by
        rw [eq]
        exact hz p.2 (eq ▸ hp)
      rw [hz0]
      simp only [neg_div,neg_add_cancel,abs_zero]
      positivity
    have hlt : p.1 < p.2 := lt_of_le_of_ne (hD0 hp).1 hdg
    have hh := ribLapse2_triangle_weighted hlt hv hd hQ hs.2.1 hL hQr (htri p hp)
      (fun _ _ => rfl) (fun q hq => h19 q (htri p hp hq))
    rw [hz p.2 (htri p hp ⟨hlt.le,le_rfl,le_rfl⟩)] at hh
    simp only [neg_div,sub_neg_eq_add] at hh
    have hm := mul_le_mul_of_nonneg_right (hgap p hp) (mul_nonneg hQ hw)
    nlinarith only [hh,hm]
  refine ⟨hstrong,?_⟩
  have he := c2phiMain_T_weight (d := d) hU hV
  have heX : (|p.1|/|p.2|)^(d+1) = (|p.1|/|p.2|)^d*|p.1|/|p.2| := by
    rw [Real.rpow_add_one (div_pos hU hV).ne']; ring
  apply hstrong.trans
  rw [he,heX]
  have hm := mul_le_mul_of_nonneg_right (hRU p hp)
    (show 0 ≤ 4*Q*((|p.1|/|p.2|)^d/|p.2|) by positivity)
  convert hm using 1 <;> ring

end CriticalCollapse.Ria279
