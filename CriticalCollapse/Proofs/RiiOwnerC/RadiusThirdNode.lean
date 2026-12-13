module

public import CriticalCollapse.Proofs.RiiOwnerC.CurvePowers
public import CriticalCollapse.Proofs.RiiOwnerC.PointwiseAlgebra
public import CriticalCollapse.Proofs.RiiOwnerC.RadiusIdentities
public import CriticalCollapse.Proofs.RiiOwnerC.FrozenBridge
public import CriticalCollapse.Proofs.GarfExact.Exact
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.RiiOwnerC.TopJets

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory
open scoped ContDiff

/-- Graph node RII-R3 (RII-MAIN-GAPS 7.3, arXiv v1 L.1826--1768):
both quantitative bounds and continuous extensions, from the full C0B/C0X
and first-lapse conclusions. The constant precedes either sign, all fields,
and the initial time. Only C3 of the standing smooth solution is needed.
The auxiliary original-chart lapse in the full V-lapse input retains the
Region I decomposition and its original-v derivative estimate. -/
theorem riiR3_of_inputs (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (C0 Cu Cv : ℝ) :
    ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ Ω2 r φ Ω2I : ℝ × ℝ → ℝ,
      let D := (fun p : ℝ × ℝ => (p.1, coordV n p.2)) ''
        (regionI c Λ uIn ∪ regionII c Λ uIn)
      (hSolSource : IsDoubleNullSolution 2 Λ D Ω2 r φ) →
      (hRiiSm : ContDiffOn ℝ ∞ Ω2 D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ φ D) →
      (hRiiC0B :
        0 < C0 ∧
        (∀ p ∈ regionIIV n c Λ uIn,
          let R := regionIIV n c Λ uIn
          (C0⁻¹ * |p.1| ≤ r p ∧ r p ≤ C0 * |p.1|) ∧
          (C0⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
              Ω2 p / partialV R r p ∧
            Ω2 p / partialV R r p ≤
              C0 * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
          (C0⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV R r p ∧
            partialV R r p ≤ C0 * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          (C0⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C0 * |p.1| ^ (c ^ 2)) ∧
          |partialU R r p + 1 / 2| ≤ C0 * |p.1| ^ 2 ∧
          |partialU R (partialV R r) p| ≤ C0 * |p.1| ^ (c ^ 2 + 1)) ∧
        ∃ r0 ru0 : ℝ × ℝ → ℝ,
          ContinuousOn r0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
          ContinuousOn ru0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
          EqOn r0 r (regionIIV n c Λ uIn) ∧
          EqOn ru0 (partialU (regionIIV n c Λ uIn) r) (regionIIV n c Λ uIn) ∧
          ∀ p ∈ coneC0Minus uIn,
            (C0⁻¹ * |p.1| ≤ r0 p ∧ r0 p ≤ C0 * |p.1|) ∧
            |ru0 p + 1 / 2| ≤ C0 * |p.1| ^ 2) →
      (hRiiC0X :
        0 < C0 ∧
        ∃ r0 γ0 h0 Ω0 q0 : ℝ × ℝ → ℝ,
          let R := regionIIV n c Λ uIn
          let S := R ∪ coneC0Minus uIn
          EqOn r0 r R ∧
          ContinuousOn γ0 S ∧ ContinuousOn h0 S ∧
          ContinuousOn Ω0 S ∧ ContinuousOn q0 S ∧
          EqOn γ0 (fun p => Ω2 p / partialV R r p) R ∧ EqOn h0 (partialV R r) R ∧
          EqOn Ω0 Ω2 R ∧ EqOn q0 (partialU R (partialV R r)) R ∧
          (∀ p ∈ coneC0Minus uIn, 0 < γ0 p ∧ 0 < h0 p ∧ 0 < Ω0 p) ∧
          (∀ p ∈ S,
            (C0⁻¹ * |p.1| ≤ r0 p ∧ r0 p ≤ C0 * |p.1|) ∧
            (C0⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ γ0 p ∧
              γ0 p ≤ C0 * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
            (C0⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ h0 p ∧
              h0 p ≤ C0 * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
            (C0⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω0 p ∧ Ω0 p ≤ C0 * |p.1| ^ (c ^ 2)))) →
      (hLapseU :
        0 < Cu ∧
        (∀ p ∈ regionIIV n c Λ uIn,
          let R := regionIIV n c Λ uIn
          let l := fun q => Real.log (Ω2 q)
          partialU R l p = partialU R l (p.1, coordV n (vCurve c Λ p.1)) +
            ∫ W in coordV n (vCurve c Λ p.1)..p.2,
              (Λ / 2) * Ω2 (p.1, W) - partialU R φ (p.1, W) * partialV R φ (p.1, W) ∧
          |partialU R l p| ≤ Cu * |p.1| ^ (-1 : ℝ)) ∧
        ∃ F : ℝ × ℝ → ℝ,
          ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
          EqOn F (partialU (regionIIV n c Λ uIn) (fun p => Real.log (Ω2 p)))
            (regionIIV n c Λ uIn)) →
      (hLapseV :
        0 < Cv ∧
        (∀ p ∈ regionIIV n c Λ uIn,
          let R := regionIIV n c Λ uIn
          let l := fun q => Real.log (Ω2 q)
          let uC := uCurve c Λ (-|p.2| ^ (2 * n))
          partialV R l p = partialV R l (uC, p.2) +
            ∫ t in uC..p.1, (Λ / 2) * Ω2 (t, p.2) - partialU R φ (t, p.2) * partialV R φ (t, p.2) ∧
          |partialV R l p| + |partialV R l (uC, p.2)| ≤
            Cv * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ (n - 1) * |uC| ^ (-1 / 2 : ℝ))) ∧
        (∀ p ∈ regionI c Λ uIn,
          Real.log ((2 * (n : ℝ)) * |p.2| ^ (c ^ 2) * Ω2I p) =
            4 * c ^ 2 * Real.log (1 + Real.sqrt (p.2 / p.1)) +
              (Real.log (Ω2I p) - Real.log (GarfExact.lapse c p)) +
              Real.log (2 * (n : ℝ) * (4 : ℝ) ^ (-2 * c ^ 2) * |p.1| ^ (c ^ 2)) ∧
          |partialV (regionI c Λ uIn)
              (fun q => Real.log ((2 * (n : ℝ)) * |q.2| ^ (c ^ 2) * Ω2I q)) p| ≤
            Cv * |p.1| ^ (-1 / 2 : ℝ) * |p.2| ^ (-1 / 2 : ℝ)) ∧
        ∃ F : ℝ × ℝ → ℝ,
          ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
          EqOn F (partialV (regionIIV n c Λ uIn) (fun p => Real.log (Ω2 p)))
            (regionIIV n c Λ uIn)) →
      let R := regionIIV n c Λ uIn
      (∀ p ∈ R,
        |partialU R (partialU R (partialV R r)) p| ≤ C * |p.1| ^ (c ^ 2) ∧
        |partialU R (partialV R (partialV R r)) p| ≤
          C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ (n - 1) *
            |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 / 2 : ℝ) * |p.1| ^ (c ^ 2 + 1))) ∧
      (∃ F G : ℝ × ℝ → ℝ,
        ContinuousOn F (R ∪ coneC0Minus uIn) ∧
        ContinuousOn G (R ∪ coneC0Minus uIn) ∧
        EqOn F (partialU R (partialU R (partialV R r))) R ∧
        EqOn G (partialU R (partialV R (partialV R r))) R) := by
  obtain ⟨K, hK, hcurve⟩ := riiR3_curve_power_uniform n hn Λ hΛ
  let B := 1 + |C0| * (1 + K) + |Cu| + |Cv|
  have hB : 0 < B := by dsimp [B]; positivity
  let C := |Λ| / 2 * B * (B * B + B)
  have hC : 0 < C := by dsimp [C]; exact mul_pos (mul_pos (div_pos (abs_pos.2 hΛ.ne) (by norm_num)) hB) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ Ω2I D hSolSource hRiiSm hRiiC0B hRiiC0X hLapseU hLapseV R
  have hsub : R ⊆ (fun p : ℝ × ℝ => (p.1, coordV n p.2)) ''
      (regionI c Λ uIn ∪ regionII c Λ uIn) := by
    rintro p ⟨q, hq, rfl⟩
    exact ⟨q, Or.inr hq, rfl⟩
  have hSol := Model2.isDoubleNullSolution_mono (solution_all_orders hSolSource hRiiSm 3 (by omega)) hsub
    (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  have hB0 : C0 ≤ B := by dsimp [B]; nlinarith only [hK, le_abs_self C0, abs_nonneg Cu, abs_nonneg Cv, abs_nonneg C0]
  have hB0K : C0 * (1 + K) ≤ B := by
    dsimp [B]
    nlinarith only [hK, le_abs_self C0, abs_nonneg Cu, abs_nonneg Cv]
  have hBu : Cu ≤ B := by dsimp [B]; nlinarith only [hK, le_abs_self Cu, abs_nonneg Cv, abs_nonneg C0]
  have hBv : Cv ≤ B := by dsimp [B]; nlinarith only [hK, le_abs_self Cv, abs_nonneg Cu, abs_nonneg C0]
  have hB0' : C0 + 1 / 2 ≤ B := by
    dsimp [B]; nlinarith only [hK, le_abs_self C0, abs_nonneg Cu, abs_nonneg Cv, abs_nonneg C0]
  have hcl : R ⊆ closure (interior R) := by
    simpa only [b0Region_eq_regionIIV hn hc] using
      (B0.reg41_subset_closure_interior (n := n) (uIn := uIn) (by omega) hΛ)
  refine ⟨?_, ?_⟩
  · intro p hp
    have hp' := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    have hX : 0 < |p.1| := abs_pos.2 hp'.2.1.ne
    have hX1 : |p.1| ≤ 1 := by rw [abs_of_neg hp'.2.1]; linarith only [hp'.1, huIn.1]
    let X := |p.1|
    let A := X ^ (c ^ 2)
    let M := |p.2| ^ (n - 1) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 / 2 : ℝ)
    have hA : 0 ≤ A := Real.rpow_nonneg hX.le _
    have hM : 0 ≤ M := by dsimp [M]; positivity
    obtain ⟨hr, _, hrv, hΩ, hru, _⟩ := hRiiC0B.2.1 p hp
    have hrp : 0 < r p := (mul_pos (inv_pos.2 hRiiC0B.1) hX).trans_le hr.1
    have hΩb : |Ω2 p| ≤ B * A := by
      rw [abs_of_pos (hSol.2.2.2.2.2.1 p hp)]
      exact hΩ.2.trans (mul_le_mul_of_nonneg_right hB0 hA)
    have hrb : |r p| ≤ B * X := by
      rw [abs_of_pos hrp]
      exact hr.2.trans (mul_le_mul_of_nonneg_right hB0 hX.le)
    have hrub : |partialU R r p| ≤ B := by
      apply le_trans (show |partialU R r p| ≤ C0 + 1 / 2 from ?_) hB0'
      have ht := abs_le.1 hru
      have hx2 : |p.1| ^ 2 ≤ 1 := by nlinarith only [hX, hX1]
      apply abs_le.2
      constructor <;> linarith only [ht.1, ht.2, mul_le_mul_of_nonneg_left hx2 hRiiC0B.1.le]
    have hlub : |partialU R (fun q => Real.log (Ω2 q)) p| ≤ B / X := by
      have hh := (hLapseU.2.1 p hp).2
      rw [Real.rpow_neg_one] at hh
      exact hh.trans (by simpa [div_eq_mul_inv, X] using
        mul_le_mul_of_nonneg_right hBu (inv_nonneg.2 hX.le))
    have hpow1 : X ^ (c ^ 2 + 1) = A * X := by
      dsimp [A]; rw [Real.rpow_add hX, Real.rpow_one]
    have hpow2 : X ^ (c ^ 2 + 2) = A * X ^ 2 := by
      dsimp [A]; rw [Real.rpow_add hX, Real.rpow_two]
    have hlvb : |partialV R (fun q => Real.log (Ω2 q)) p| ≤ B * (A * X + M) := by
      have hh := (hLapseV.2.1 p hp).2
      have hh' : |partialV R (fun q => Real.log (Ω2 q)) p| ≤ Cv * (X ^ (c ^ 2 + 1) + M) :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans hh
      rw [hpow1] at hh'
      exact hh'.trans (mul_le_mul_of_nonneg_right hBv (by positivity))
    have hrvb : |partialV R r p| ≤ B * (A * X ^ 2 + X * M) := by
      have hrvp : 0 < partialV R r p :=
        (mul_pos (inv_pos.2 hRiiC0B.1) (by positivity)).trans_le hrv.1
      rw [abs_of_pos hrvp]
      have hh := hcurve c hc uIn huIn p hp
      change |p.2| ^ (2 * (n : ℝ) - 1) ≤ K * X * M at hh
      have hi : C0 * (X ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤
          B * (A * X ^ 2 + X * M) := by
        rw [hpow2]
        have ht := mul_le_mul_of_nonneg_left hh hRiiC0B.1.le
        have hb := mul_le_mul_of_nonneg_right hB0K
          (show 0 ≤ A * X ^ 2 + X * M by positivity)
        nlinarith only [ht, hb, mul_nonneg (mul_nonneg hRiiC0B.1.le hK.le) (mul_nonneg hA (sq_nonneg X)),
          mul_nonneg hRiiC0B.1.le (mul_nonneg hX.le hM)]
      exact hrv.2.trans hi
    constructor
    · rw [radius_uuv hSol hp]
      exact radius_uuv_coefficient_bound hX hA hB.le hΩb hrb hlub hrub
    · rw [radius_uvv hSol hp (hcl hp)]
      have hh := radius_uvv_coefficient_bound (Λ := Λ) hX.le hA hB.le hΩb hrb hlvb hrvb
      have he1 : A ^ 2 * X ^ 2 = X ^ (2 * c ^ 2 + 2) := by
        dsimp [A]
        rw [← Real.rpow_natCast (X ^ (c ^ 2)) 2, ← Real.rpow_mul hX.le,
          ← Real.rpow_two X, ← Real.rpow_add hX]
        congr 1
        ring
      have he2 : A * X * M = M * X ^ (c ^ 2 + 1) := by rw [hpow1]; ring
      simpa only [C, he1, he2, X, M] using hh
  · obtain ⟨r0, ru0, hrc, hruc, hre, hrue, _⟩ := hRiiC0B.2.2
    obtain ⟨_, _, γ0, rv0, Ω0, q0, _, _, hrvc, hΩc, _, _, hrve, hΩe, _⟩ := hRiiC0X
    obtain ⟨lu0, hluc, hlue⟩ := hLapseU.2.2
    obtain ⟨lv0, hlvc, hlve⟩ := hLapseV.2.2.2
    let F := fun p => (Λ / 2) * Ω0 p * (r0 p * lu0 p + ru0 p)
    let G := fun p => (Λ / 2) * Ω0 p * (r0 p * lv0 p + rv0 p)
    refine ⟨F, G, (hΩc.const_mul _).mul ((hrc.mul hluc).add hruc),
      (hΩc.const_mul _).mul ((hrc.mul hlvc).add hrvc), ?_, ?_⟩
    · intro p hp
      dsimp [F]
      rw [hΩe hp, hre hp, hlue hp, hrue hp, radius_uuv hSol hp]
    · intro p hp
      dsimp [G]
      rw [hΩe hp, hre hp, hlve hp, hrve hp, radius_uvv hSol hp (hcl hp)]

end CriticalCollapse.RiiOwnerC
