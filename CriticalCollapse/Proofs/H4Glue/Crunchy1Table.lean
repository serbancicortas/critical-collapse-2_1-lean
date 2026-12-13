module

public import CriticalCollapse.Proofs.H4Glue.Crunchy1BackgroundAdapter
public import CriticalCollapse.Proofs.B0ChainC.TableMono

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set MeasureTheory Upg277 B0x287 B0 Elem

/-- Graph node H4-RII#exponent-bookkeeping, coefficient and chart
substitution (BRANCH-ZERO L114–144): convert every printed source row,
including both preliminary radius rows, to the rational n form used
by the finite monomial proof. The enlarged coefficient is fixed in advance. -/
theorem h4Rii_source_table
    {n : ℕ} (hn : 4 ≤ n) {Λ uin CI C : ℝ}
    (hCI : 0 < CI) (hIC : CI ≤ C) {Ω r φ : ℝ × ℝ → ℝ}
    (hTable :
 (      let D := toUV n '' B0.regionII n Λ uin
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let _dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ (2 : ℕ) - 1 / 2) *
          (|Λ| / (b0c n ^ (2 : ℕ) + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ (2 : ℕ)) *
            |p.1| ^ (b0c n ^ (2 : ℕ) + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ω p / dV r p
      let logQ := fun p => Real.log (Ω p)
(∀ p ∈ D,
        -- `C0 estimates II`
        CI⁻¹ * |p.1| ≤ r p ∧ r p ≤ CI * |p.1| ∧
        CI⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ CI * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ∧
        CI⁻¹ * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV r p ∧
        dV r p ≤ CI * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        CI⁻¹ * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ≤ Ω p ∧ Ω p ≤ CI * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        -- `du φ leading asymptotic`
        |dU φ p - (b0c n / |p.1|)| ≤ CI * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φ II`
        |dV φ p| ≤ CI * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        |dU (dV φ) p| ≤ CI * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ))) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ CI * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          CI * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV r) p| ≤ CI * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU r) p| ≤ CI * |p.1| ∧
        -- `bound for dV2 φ II`
        |Real.sqrt (r p) * dV (dV φ) p| ≤ CI * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 5 / 2)) ∧
        |dU (dV (dV φ)) p| ≤
          CI * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ CI * (|p.1| ^ ((b0c n) ^ (2 : ℕ)) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          CI * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV r)) p| ≤ CI * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        |dU (dV (dV r)) p| ≤ CI * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV r)) p| ≤ CI * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 4) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φ II`
        |Real.sqrt (r p) * dV (dV (dV φ)) p| ≤
          CI * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ CI * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV r))) p| ≤ CI * (|p.1| ^ (4 * (b0c n) ^ (2 : ℕ) + 5) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3)))))
    (hpre : ∀ p ∈ B0.toUV n '' B0.regionII n Λ uin,
      |r p+p.1/2| ≤ CI*|p.1|^(Elem.b0c n^2+2) ∧
      |partialU (B0.toUV n '' B0.regionII n Λ uin) r p+1/2| ≤ CI*|p.1|^2) :
 ∀ p ∈ (B0.toUV n '' B0.regionII n Λ uin),
        let c2 := (2*(n:ℝ)-1)/(2*(n:ℝ))
        |r p+p.1/2| ≤ C*|p.1|^(c2+2) ∧
        |partialU (B0.toUV n '' B0.regionII n Λ uin) r p+1/2| ≤ C*|p.1|^2 ∧
        let dU := partialU (B0.toUV n '' B0.regionII n Λ uin)
        let dV := partialV (B0.toUV n '' B0.regionII n Λ uin)
        let γV := fun q => Ω q / dV r q
        let lΩV := fun q => Real.log (Ω q);
        C⁻¹ * |p.1| ≤ r p ∧ r p ≤ C * |p.1| ∧
        C⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n:ℝ) - 1) * |p.1| ^ (-c2))⁻¹ ≤ γV p ∧
        γV p ≤ C * (|p.1| ^ 2 + |p.2| ^ (2 * (n:ℝ) - 1) * |p.1| ^ (-c2))⁻¹ ∧
        C⁻¹ * (|p.1| ^ (c2 + 2) + |p.2| ^ (2 * (n:ℝ) - 1)) ≤ dV r p ∧
        dV r p ≤ C * (|p.1| ^ (c2 + 2) + |p.2| ^ (2 * (n:ℝ) - 1)) ∧
        C⁻¹ * |p.1| ^ (c2) ≤ Ω p ∧ Ω p ≤ C * |p.1| ^ (c2) ∧
        -- `du phi leading asymptotic`
        |dU φ p - (Real.sqrt c2 / |p.1|)| ≤ C * |p.1| ^ (1-c2*(c2+1)) ∧
        -- `bound for dV phi II`
        |dV φ p| ≤ C * (|p.2| ^ ((n:ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c2 + 1)) ∧
        |dU (dV φ) p| ≤ C * (|p.2| ^ ((n:ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (c2)) ∧
        -- `bound for du Omega II`
        |dU lΩV p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV lΩV p| + |dV lΩV (uCurve (Elem.b0c n) Λ (-|p.2|^(2*n)), p.2)| ≤
          C * (|p.1| ^ (c2 + 1) + |p.2| ^ ((n:ℝ) - 1) * |uCurve (Elem.b0c n) Λ (-|p.2|^(2*n))| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV r) p| ≤ C * (|p.1| ^ (2 * c2 + 3) +
          |p.1| ^ (c2 + 2) * |p.2| ^ ((n:ℝ) - 1) * |uCurve (Elem.b0c n) Λ (-|p.2|^(2*n))| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n:ℝ) - 2)) ∧
        -- L.1732
        |dU (dU r) p| ≤ C * |p.1| ∧
        -- `bound for dV2 phi II`
        |Real.sqrt (r p) * dV (dV φ) p| ≤ C * (|p.2| ^ ((n:ℝ) - 2) + |p.1| ^ (2 * c2 + 5 / 2)) ∧
        |dU (dV (dV φ)) p| ≤
          C * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n:ℝ) - 2) + |p.1| ^ (2 * c2 + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV lΩV) p| ≤ C * (|p.1| ^ (c2) + |p.2| ^ ((n:ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV lΩV) p| ≤
          C * (|p.1| ^ (2 * c2 + 2) + |p.2| ^ ((n:ℝ) - 2) * |uCurve (Elem.b0c n) Λ (-|p.2|^(2*n))| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV r)) p| ≤ C * |p.1| ^ (c2) ∧
        |dU (dV (dV r)) p| ≤ C * (|p.1| ^ (2 * c2 + 2) +
          |p.2| ^ ((n:ℝ) - 1) * |uCurve (Elem.b0c n) Λ (-|p.2|^(2*n))| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c2 + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV r)) p| ≤ C * (|p.1| ^ (3 * c2 + 4) +
          |p.1| ^ (c2 + 2) * |p.2| ^ ((n:ℝ) - 2) * |uCurve (Elem.b0c n) Λ (-|p.2|^(2*n))| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n:ℝ) - 3)) ∧
        -- `bound for dV3 phi II`
        |Real.sqrt (r p) * dV (dV (dV φ)) p| ≤
          C * (|p.1| ^ (3 * c2 + 7 / 2) + |p.2| ^ ((n:ℝ) - 3) +
          |p.2| ^ ((n:ℝ) - 2) * |uCurve (Elem.b0c n) Λ (-|p.2|^(2*n))| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c2 + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV lΩV)) p| ≤ C * (|p.1| ^ (3 * c2 + 3) +
          |p.2| ^ ((n:ℝ) - 2) * |uCurve (Elem.b0c n) Λ (-|p.2|^(2*n))| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n:ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV r))) p| ≤ C * (|p.1| ^ (4 * c2 + 5) +
          |p.1| ^ (c2 + 2) * |p.2| ^ ((n:ℝ) - 2) * |uCurve (Elem.b0c n) Λ (-|p.2|^(2*n))| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n:ℝ) - 3)) := by
  have ht := B0ChainC.b0In41_table_mono hCI hIC hTable
  intro p hp
  have h := ht p hp
  have hc2 := Elem.b0c_sq_eq n hn
  have hc : Elem.b0c n = Real.sqrt ((2*(n:ℝ)-1)/(2*(n:ℝ))) := rfl
  have hpow : B0.b0vOfV n p.2 = -|p.2|^(2*n) := by
    unfold B0.b0vOfV
    rw [show 2*(n:ℝ) = ((2*n:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  simp only [hc2,Elem.b0alpha,hpow] at h
  have hp0 := (hpre p hp).1
  rw [hc2] at hp0
  have hp1 := (hpre p hp).2
  refine ⟨hp0.trans (by gcongr),hp1.trans (by gcongr),?_⟩
  simpa only [hc2,Elem.b0alpha,hc] using h

end CriticalCollapse.H4Glue
