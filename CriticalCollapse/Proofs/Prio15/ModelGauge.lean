module

public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource
public import CriticalCollapse.Proofs.CovRootA.PaperSolution
public import CriticalCollapse.Proofs.H4Glue.BackgroundInitial
public import CriticalCollapse.Proofs.Prio15.ModelLimit
public import CriticalCollapse.Proofs.Prio15.SourceCoordinates
public import CriticalCollapse.Proofs.Prio15.SourceDatum

@[expose] public section

namespace CriticalCollapse.Prio15

open Set Filter Topology B0 B0x287 B0ChainB Elem DoubleNull Riabc272
open scoped ContDiff

/-- Graph node GT-35. Apply the gauge change
to every lambda-zero source background of Propositions 4.1 and 5.1 on
the physical mixed-chart domain. The standing background has the full
landed B0-BG interface, with both estimate tables on the same fields. -/
theorem gt35_modelGauge (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ κ C C_I : ℝ,
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    ∀ (hBackground : by exact (
        (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
          (∀ k : ℕ,
            ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
            ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
            ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
          ∀ u ∈ Ico uIn 0,
            r (u, b0VGamma n u) = 0 ∧
            hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
            φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
            partialV (b0P n uIn V0) r (u, b0VGamma n u) /
              (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
        (∀ p ∈ b0D uIn,
          partialV (b0D uIn) (fun q => r (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
            ∫ u' in p.1..p.2, paperLapse n Ω2 (u',p.2) * r (toUV n (u',p.2)) ∧
          1 / 2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p ∧
          (p.2 - p.1) / 2 ≤ r (toUV n p)) ∧
        (∀ p ∈ regionExt uIn V0,
          κ / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ≤ partialV (regionExt uIn V0) r p ∧
          0 < κ / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)) ∧
        ((∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
          ∀ p ∈ regionExt uIn V0,
            r (p.1,0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1,0) ∧ 0 < |p.1| / 2) ∧
        (∀ Vflat ∈ Ioc 0 V0,
          let rIn := gaugeF uIn r Vflat / 2
          let rBg := gaugeF uIn r V0 / 2
          (∀ ρ ∈ Icc 0 rIn, initialScalar n uIn V0 r φ ρ =
            φ (uIn,Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) (2 * ρ))) ∧
          ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rIn) ∧
          ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rBg) ∧
          (Vflat < V0 → rIn < rBg) ∧
          derivWithin (initialScalar n uIn V0 r φ) (Icc 0 rIn) 0 = b0c n / |uIn|) ∧
        (0 < C_I ∧ 0 < C ∧ (let D := toUV n '' B0.regionII n Λ uIn
          let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
          let dVa := fun p : ℝ × ℝ =>
            (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ (2 : ℕ) - 1 / 2) *
              (|Λ| / (b0c n ^ (2 : ℕ) + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ (2 : ℕ)) *
                |p.1| ^ (b0c n ^ (2 : ℕ) + 2)
          let dU := partialU D
          let dV := partialV D
          let gammaQ := fun p => Ω2 p / dV r p
          let logQ := fun p => Real.log (Ω2 p)
          (∀ p ∈ D,
            -- `C0 estimates II`
            C_I⁻¹ * |p.1| ≤ r p ∧ r p ≤ C_I * |p.1| ∧
            C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ≤ gammaQ p ∧
            gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ∧
            C_I⁻¹ * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV r p ∧
            dV r p ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
            C_I⁻¹ * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ≤ Ω2 p ∧ Ω2 p ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
            -- `du φ leading asymptotic`
            |dU φ p - (b0c n / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
            -- `bound for dV φ II`
            |dV φ p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
            |dU (dV φ) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ))) ∧
            -- `bound for du Omega II`
            |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
            -- `bound for dV Omega II`
            |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
              C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
            -- `bound for dV2 r II`
            |dV (dV r) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 3) +
              |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
              |p.2| ^ (2 * (n : ℝ) - 2)) ∧
            -- L.1732
            |dU (dU r) p| ≤ C_I * |p.1| ∧
            -- `bound for dV2 φ II`
            |Real.sqrt (r p) * dV (dV φ) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 5 / 2)) ∧
            |dU (dV (dV φ)) p| ≤
              C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 1)) ∧
            -- `bound for dudV Omega II`
            |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ)) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
            -- `bound for dV2 Omega II`
            |dV (dV logQ) p| ≤
              C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
            -- `bound for 3 der of r II`
            |dU (dU (dV r)) p| ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
            |dU (dV (dV r)) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) +
              |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
            -- `bound for dV3 r II`
            |dV (dV (dV r)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 4) +
              |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
              |p.2| ^ (2 * (n : ℝ) - 3)) ∧
            -- `bound for dV3 φ II`
            |Real.sqrt (r p) * dV (dV (dV φ)) p| ≤
              C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
              |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 3 / 2)) ∧
            -- `bound for dV3 Omega II`
            |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 3) +
              |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
            -- `bound for dV4 r II`
            |dV (dV (dV (dV r))) p| ≤ C_I * (|p.1| ^ (4 * (b0c n) ^ (2 : ℕ) + 5) +
              |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3))) ∧
          (∀ p ∈ D,
            |r p+p.1/2| ≤ C_I*|p.1|^((b0c n)^(2 : ℕ)+2) ∧
            |dU r p+1/2| ≤ C_I*|p.1|^(2 : ℕ) ∧
            |dV r p-dVa p| ≤ C_I*|dVa p| *|p.1|^(2-b0alpha n)) ∧
          (let RI := B0.regionI n Λ uIn
           let thetaC := fun v =>
             let p := (uCurve (b0c n) Λ v,v)
             Real.sqrt (r (toUV n p))*partialV RI (φ ∘ toUV n) p /
               partialV RI (r ∘ toUV n) p
           let phiC := fun u => φ (u,b0VC n Λ u)
           let approx := phiA (b0c n) Λ thetaC phiC
           let psi := fun p : ℝ × ℝ => φ p-approx (p.1,b0vOfV n p.2)
           (∀ p ∈ D,
             |approx (p.1,b0vOfV n p.2)+b0c n*Real.log (-p.1)-2*b0c n*Real.log 2| ≤
               C_I*|p.1|^(2-b0alpha n) ∧
             let E := regionIIRect n (b0c n) Λ uIn p.1 p.2
             (∫ W in b0VC n Λ p.1..p.2, (partialV E psi (p.1,W))^2)+
               (∫ u' in p.1..uC p.2, ∫ W in b0VC n Λ u'..p.2,
                 |u'|⁻¹*(partialV E psi (u',W))^2) ≤
                   |p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2))) ∧
           ∀ u ∈ Ico uIn 0, approx (u,Elem.b0vC n Λ u) = phiC u)) ∧
        (∀ p ∈ regionExt uIn V0,
            C⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C * |Real.log (-p.1)| ∧
            C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φ p| ∧
            |partialU (regionExt uIn V0) φ p| ≤ C * |p.1|⁻¹ ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (regionExt uIn V0))^[j] φ) p| ≤
                C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (regionExt uIn V0))^[j - 1]
                (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
                  C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
            |r p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
            |partialU (regionExt uIn V0) r p + 1 / 2| ≤
              C * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
            |partialV (regionExt uIn V0) r p - κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
              C * (|κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
            (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
            |partialU (regionExt uIn V0) r p| ≤ C ∧
            (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
              |((partialV (regionExt uIn V0))^[i - 1]
                (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
                  C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
            C⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
            |partialU (regionExt uIn V0) Ω2 p| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
                C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (regionExt uIn V0))^[j - 1]
                (partialU (regionExt uIn V0)
                  (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
                C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)))))),
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (b0D uIn)
        (paperLapse n Ω2) (fun p => r (toUV n p)) (fun p => φ (toUV n p))) ∧
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ω2)
        (fun p => r (toUV n p)) (fun p => φ (toUV n p)) ∧
      let J := Icc (b0VGamma n uIn) V0
      let H : ℝ → ℝ := fun V => 2 * r (uIn, V)
      let f : ℝ → ℝ := fun s => H (b0VGamma n s)
      let fi := Function.invFunOn f (Ico uIn 0)
      let Hi := Function.invFunOn H J
      let R := r (uIn, V0)
      let t0 := H 0
      let D0 := {p ∈ domainOfDependence R | p.1 < t0}
      let rm : ℝ × ℝ → ℝ := fun p => r (fi p.1, Hi p.2)
      let φm : ℝ × ℝ → ℝ := fun p => φ (fi p.1, Hi p.2)
      let Ωm : ℝ × ℝ → ℝ := fun p => Ω2 (fi p.1, Hi p.2) /
        (derivWithin f (Ico uIn 0) (fi p.1) * derivWithin H J (Hi p.2))
      ContDiffOn ℝ 4 H J ∧
      (∀ V ∈ J, derivWithin H J V = 2 * partialV (b0P n uIn V0) r (uIn, V) ∧
        0 < derivWithin H J V) ∧
      (∀ k : ℕ, ContDiffOn ℝ k f (Ico uIn 0)) ∧
      Tendsto (fun s => derivWithin f (Ico uIn 0) s / |s| ^ (-(b0c n ^ 2)))
        (𝓝[<] 0) (𝓝 (derivWithin H J 0 / (2 * (n : ℝ)))) ∧
      0 < derivWithin H J 0 / (2 * (n : ℝ)) ∧
      Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop ∧
      0 < t0 ∧ t0 < 2 * R ∧
      IsDoubleNullSolution 3 Λ D0 Ωm rm φm ∧
      (∀ p ∈ b0P n uIn V0,
        rm (f p.1, H p.2) = r p ∧ φm (f p.1, H p.2) = φ p ∧
        Ωm (f p.1, H p.2) = Ω2 p /
          (derivWithin f (Ico uIn 0) p.1 * derivWithin H J p.2)) ∧
      (∀ v0 : ℝ, Tendsto Ωm (𝓝[D0] (t0, v0)) (𝓝 0)) ∧
      IsIncrDiffeoOn 4 H Hi J (Icc 0 (2 * R)) ∧
      IsIncrDiffeoOn 4 f fi (Ico uIn 0) (Ico 0 t0) ∧
      (fun p : ℝ × ℝ => (f p.1, H p.2)) '' b0P n uIn V0 = D0 ∧
      (∀ v ∈ Icc 0 (2 * R), rm (0, v) = v / 2) := by
  let UI := bootstrapThreshold Λ (b0c n ^ 2) (b0K n Λ)
  have hc := (b0Par_c_sq_mem n hn).2 (b0Par_c_sq_mem n hn).1
  have hUI : 0 < UI := riaBc_threshold_positive hΛ hc.1 hc.2 (b0K_pos n hΛ)
  refine ⟨UI, hUI, ?_⟩
  intro κ CE CI uIn V0 hu huIn hV0 Ω2 r φ hBackground
  obtain ⟨hSOL, hMono, hExt, _, _, hTables⟩ := hBackground
  obtain ⟨_, _, hInterior, hExterior⟩ := hTables
  have hPaper := CovRootA.covPaperCentre_fromSolution_of_inputs hn huIn hV0 hSOL
  have hCenter : HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ω2)
      (fun p => r (toUV n p)) (fun p => φ (toUV n p)) := by
    apply H4Glue.h4Rii_background_centerData hn huIn hV0 hSOL.1 (hPaper.1 3 (by norm_num))
    · intro q hq
      have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hJ : 0 < 2 * (n : ℝ) * |b0Vchart n q.2| ^ (2 * (n : ℝ) - 1) :=
        mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg hq.2.2).ne) _)
      exact ⟨rfl, rfl, (mul_div_cancel₀ _ hJ.ne').symm⟩
    · intro u hu
      have hs := hSOL.2.2 u hu
      exact ⟨hs.1, hs.2.1, hs.2.2.1, (hPaper.2 u hu).2.1⟩
    · exact hMono
  refine ⟨hSOL.1, hPaper.1, hCenter, ?_⟩
  have hcut : |uIn| ≤ UI := hu
  have hRegionI := gt35_regionIData hn hΛ huIn hcut hPaper.1 hCenter
  have hLapseI := gt35_regionILapse_bound hn hΛ huIn hcut
    (hRegionI.1 2 le_rfl) hRegionI.2.2.2.2.1
  let C1 := 3 * (n : ℝ) * Real.exp (1 / 2)
  have hLapse : ∀ p ∈ b0P n uIn V0,
      |Ω2 p| ≤ max C1 (max CI CE) * |p.1| ^ (b0c n ^ 2) := by
    intro p hp
    rw [abs_of_pos (hSOL.1.2.2.2.2.2.1 p hp)]
    have hpow : 0 ≤ |p.1| ^ (b0c n ^ 2) := Real.rpow_nonneg (abs_nonneg _) _
    by_cases hv : p.2 < 0
    · have himage : p ∈ toUV n '' b0D uIn := by
        rw [toUV_image_b0D (by omega : 1 ≤ n)]
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hv⟩
      obtain ⟨q, hq, rfl⟩ := himage
      by_cases hqI : q.2 ≤ b0vC n Λ q.1
      · have hmem : q ∈ B0.regionI n Λ uIn :=
          ⟨hq.1, hq.2.1.trans_lt hq.2.2, hq.2.1, hqI⟩
        exact (hLapseI _ (mem_image_of_mem _ hmem)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
      · have hmem : q ∈ B0.regionII n Λ uIn :=
          ⟨hq.1, hq.2.1.trans_lt hq.2.2, (not_le.mp hqI).le, hq.2.2⟩
        obtain ⟨_, _, _, _, _, _, _, hO, _⟩ :=
          hInterior.1 _ (mem_image_of_mem _ hmem)
        exact hO.trans (mul_le_mul_of_nonneg_right
          ((le_max_left CI CE).trans (le_max_right _ _)) hpow)
    · have hmem : p ∈ regionExt uIn V0 := ⟨hp.1, hp.2.1, le_of_not_gt hv, hp.2.2.2⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hO, _⟩ := hExterior p hmem
      exact hO.trans (mul_le_mul_of_nonneg_right
        ((le_max_right CI CE).trans (le_max_right _ _)) hpow)
  intro J H f fi Hi R t0 D0 rm φm Ωm
  obtain ⟨hH, hdH, hz, hf, hnorm, htop⟩ :=
    gt35_sourceCoordinates_of_inputs hn hΛ huIn hV0 hSOL hExt
  obtain ⟨dH, df, ht0, htR, himage, hSol, hFields, hCone⟩ :=
    gt35_sourceSolution_of_inputs hn hΛ huIn hV0 hSOL hExt
  have hp : ∀ V ∈ J, 0 < derivWithin H J V := fun V hV => (hdH V hV).2
  have hzero : (0 : ℝ) ∈ J := ⟨(b0Vchart_neg huIn).le, hV0.le⟩
  have hN : 0 < 2 * (n : ℝ) := by
    have hFour : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hq : 0 < b0c n ^ 2 := sq_pos_of_pos (b0Par_c_pos n hn)
  have hLimit := gt35_modelLapse_boundary hn huIn hV0 hq hH hp hz hLapse
  have hR : H V0 / 2 = R := by dsimp only [H, R]; ring
  rw [hR] at hLimit
  exact ⟨hH, hdH, hf, hnorm, div_pos (hp 0 hzero) hN, htop, ht0, htR, hSol,
    hFields, hLimit, dH, df, himage, hCone⟩


/-- The GT-35 gauge on the source solution supplied by the landed
background construction. The common cutoff and upper width depend only
on n and Λ and are chosen before the cone, width and all fields. -/
theorem gt35_modelGauge_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (b0D uIn)
        (paperLapse n Ω2) (fun p => r (toUV n p)) (fun p => φ (toUV n p))) ∧
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ω2)
        (fun p => r (toUV n p)) (fun p => φ (toUV n p)) ∧
      let J := Icc (b0VGamma n uIn) V0
      let H : ℝ → ℝ := fun V => 2 * r (uIn, V)
      let f : ℝ → ℝ := fun s => H (b0VGamma n s)
      let fi := Function.invFunOn f (Ico uIn 0)
      let Hi := Function.invFunOn H J
      let R := r (uIn, V0)
      let t0 := H 0
      let D0 := {p ∈ domainOfDependence R | p.1 < t0}
      let rm : ℝ × ℝ → ℝ := fun p => r (fi p.1, Hi p.2)
      let φm : ℝ × ℝ → ℝ := fun p => φ (fi p.1, Hi p.2)
      let Ωm : ℝ × ℝ → ℝ := fun p => Ω2 (fi p.1, Hi p.2) /
        (derivWithin f (Ico uIn 0) (fi p.1) * derivWithin H J (Hi p.2))
      ContDiffOn ℝ 4 H J ∧
      (∀ V ∈ J, derivWithin H J V = 2 * partialV (b0P n uIn V0) r (uIn, V) ∧
        0 < derivWithin H J V) ∧
      (∀ k : ℕ, ContDiffOn ℝ k f (Ico uIn 0)) ∧
      Tendsto (fun s => derivWithin f (Ico uIn 0) s / |s| ^ (-(b0c n ^ 2)))
        (𝓝[<] 0) (𝓝 (derivWithin H J 0 / (2 * (n : ℝ)))) ∧
      0 < derivWithin H J 0 / (2 * (n : ℝ)) ∧
      Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop ∧
      0 < t0 ∧ t0 < 2 * R ∧
      IsDoubleNullSolution 3 Λ D0 Ωm rm φm ∧
      (∀ p ∈ b0P n uIn V0,
        rm (f p.1, H p.2) = r p ∧ φm (f p.1, H p.2) = φ p ∧
        Ωm (f p.1, H p.2) = Ω2 p /
          (derivWithin f (Ico uIn 0) p.1 * derivWithin H J p.2)) ∧
      (∀ v0 : ℝ, Tendsto Ωm (𝓝[D0] (t0, v0)) (𝓝 0)) ∧
      IsIncrDiffeoOn 4 H Hi J (Icc 0 (2 * R)) ∧
      IsIncrDiffeoOn 4 f fi (Ico uIn 0) (Ico 0 t0) ∧
      (fun p : ℝ × ℝ => (f p.1, H p.2)) '' b0P n uIn V0 = D0 ∧
      (∀ v ∈ Icc 0 (2 * R), rm (0, v) = v / 2) := by
  obtain ⟨UG, hUG, hGauge⟩ := gt35_modelGauge n hn Λ hΛ
  obtain ⟨UB, Vstar, κ, CE, CI, hUB, hVstar, _, _, _, hBackground⟩ :=
    B0ChainC.b0Bg_source n hn Λ hΛ
  refine ⟨min UG UB, Vstar, lt_min hUG hUB, hVstar, ?_⟩
  intro uIn V0 hu huIn hV0 hWidth
  obtain ⟨Ω2, r, φ, hBG⟩ :=
    hBackground uIn V0 (hu.trans (min_le_right _ _)) huIn hV0 hWidth
  exact ⟨Ω2, r, φ, hGauge κ CE CI uIn V0 (hu.trans (min_le_left _ _)) huIn hV0
    Ω2 r φ hBG⟩

end CriticalCollapse.Prio15
