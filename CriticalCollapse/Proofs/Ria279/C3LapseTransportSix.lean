module

public import CriticalCollapse.Proofs.Ria279.C3LapseCentreSourceSix
public import CriticalCollapse.Proofs.Ria279.C3LapseTransportFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Rij276

/-- Graph node RIB-C3LAPSE, B25 transport (RI-GAPS-B L347–351):
C2 regularity of the first outgoing jet suffices for the exact incoming
integral and quantitative estimate. The source wrapper derives this input. -/
theorem ribC3lapse_B25_firstJet6 {D : Set (ℝ × ℝ)} {Λ c CN : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) (hφ3 : ContDiffOn ℝ 3 φ D) (hL2 : ContDiffOn ℝ 2 (partialV D (logLapseError Ω c)) D)
    (hcl : ∀ q ∈ D, q ∈ closure (interior D))
    (htri : ∀ p ∈ D, centreTriangle p.1 p.2 ⊆ D) (hCN : 0 ≤ CN)
    (hz : ∀ t, (t,t) ∈ D → partialV D (partialV D (partialV D (logLapseError Ω c))) (t,t) = 0)
    (h24 : ∀ p ∈ D, |partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) p| ≤
      CN*|p.1|^(c^2)*|p.2|^(-c^2-2)) :
    ∀ p ∈ D,
      partialV D (partialV D (partialV D (logLapseError Ω c))) p =
        -∫ s in p.1..p.2, partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) (s,p.2) ∧
      |partialV D (partialV D (partialV D (logLapseError Ω c))) p| ≤
        CN*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := by
  have hL1 := contDiffOn_partialV (n := 1) hL2 hs.2.1
  have hQ1 := contDiffOn_partialV (n := 1) (ribC3lapse_waveSourceRegularity (c := c) hs hD0 hφ3) hs.2.1
  have he : EqOn (partialU D (partialV D (partialV D (logLapseError Ω c))))
      (partialV D (partialU D (partialV D (logLapseError Ω c)))) D :=
    fun q hq => partialU_partialV_comm hL2 hs.2.1 hq (hcl q hq)
  intro p hp
  have hv := (hD0 hp).2
  have hu := (hD0 hp).1.trans_lt hv
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  by_cases hdg : p.1 = p.2
  · have eq : p = (p.2,p.2) := Prod.ext hdg rfl
    have hz0 := hz p.2 (eq ▸ hp)
    rw [eq,hz0,intervalIntegral.integral_same,neg_zero]
    refine ⟨rfl,?_⟩
    simp only [abs_zero]
    exact mul_nonneg (mul_nonneg hCN (Real.rpow_nonneg (abs_nonneg p.2) _)) (Real.rpow_nonneg (abs_nonneg p.2) _)
  · have hlt : p.1 < p.2 := lt_of_le_of_ne (hD0 hp).1 hdg
    have hcenter : (p.2,p.2) ∈ D := htri p hp ⟨hlt.le,le_rfl,le_rfl⟩
    have hid := ribLapse2_triangle_transport_identity hlt hs.2.1 hL1 hQ1 (htri p hp) he p.2 ⟨hlt.le,le_rfl⟩
    rw [hz p.2 hcenter] at hid
    have hi : partialV D (partialV D (partialV D (logLapseError Ω c))) p =
        -∫ s in p.1..p.2, partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) (s,p.2) := by
      change 0-partialV D (partialV D (partialV D (logLapseError Ω c))) p = _ at hid
      linarith only [hid]
    refine ⟨hi,?_⟩
    have hb (q : ℝ × ℝ) (hq : q ∈ centreTriangle p.1 p.2) :
        |partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) q| ≤
          CN*(|p.1|^(c^2)*|p.2|^(-c^2-2)) := by
      have hqD := htri p hp hq
      have hqu : q.1 < 0 := (hD0 hqD).1.trans_lt (hD0 hqD).2
      have hqv := (hD0 hqD).2
      have hUq : |q.1| ≤ |p.1| := by rw [abs_of_neg hqu,abs_of_neg hu]; linarith only [hq.1]
      have hVq : |p.2| ≤ |q.2| := by rw [abs_of_neg hv,abs_of_neg hqv]; linarith only [hq.2.2]
      have hm := mul_le_mul
        (Real.rpow_le_rpow (abs_nonneg q.1) hUq (sq_nonneg c))
        (Real.rpow_le_rpow_of_nonpos (z := -c^2-2) hV hVq (by nlinarith only [sq_nonneg c]))
        (Real.rpow_nonneg (abs_nonneg q.2) (-c^2-2)) (Real.rpow_nonneg (abs_nonneg p.1) (c^2))
      have hh := h24 q hqD
      have hh' : |partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) q| ≤
          CN*(|q.1|^(c^2)*|q.2|^(-c^2-2)) := by simpa only [mul_assoc] using hh
      exact hh'.trans (mul_le_mul_of_nonneg_left hm hCN)
    have hh := ribLapse2_triangle_transport_bound hlt hs.2.1 hL1 hQ1 (htri p hp) he hb p.2 ⟨hlt.le,le_rfl⟩
    rw [hz p.2 hcenter,sub_zero] at hh
    have hgap : p.2-p.1 ≤ |p.1| := by rw [abs_of_neg hu]; linarith only [hv]
    have hm := mul_le_mul_of_nonneg_left hgap
      (mul_nonneg hCN (mul_nonneg (Real.rpow_nonneg (abs_nonneg p.1) (c^2)) (Real.rpow_nonneg (abs_nonneg p.2) (-c^2-2))))
    calc
      _ ≤ CN*(|p.1|^(c^2)*|p.2|^(-c^2-2))*(p.2-p.1) := hh
      _ ≤ CN*(|p.1|^(c^2)*|p.2|^(-c^2-2))*|p.1| := hm
      _ = _ := by rw [Real.rpow_add_one hU.ne']; ring

end CriticalCollapse.Ria279
