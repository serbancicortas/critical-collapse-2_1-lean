module

public import CriticalCollapse.Proofs.RiEps.BondiWeighted

@[expose] public section
namespace CriticalCollapse.RiEps

/-- RIE-BCU, preparation for source normalization: the BCL
conversion can recover the three outgoing null jets from their
Bondi radial bounds using the same radius derivative weights. -/
theorem bcl_inverseWeighted_algebra {p h j a b d R M w V : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hV : 0 < V) (hR : 0 ≤ R)
    (hh : |h| ≤ R/V) (hj : |j| ≤ R/V^2)
    (ha : |a/p| ≤ M*w/V)
    (hb : |b/p^2-h*a/p^3| ≤ M*w/V^2)
    (hd : |d/p^3-3*h*b/p^4-j*a/p^4+3*h^2*a/p^5| ≤ M*w/V^3) :
    |a| ≤ M*w/V ∧
    |b| ≤ (1+R)*M*w/V^2 ∧
    |d| ≤ (1+4*R)*M*w/V^3 := by
  let A := a/p
  let B := b/p^2-h*a/p^3
  let D := d/p^3-3*h*b/p^4-j*a/p^4+3*h^2*a/p^5
  have eqA : a = p*A := by dsimp [A]; field_simp
  have eqB : b = p^2*B+h*A := by dsimp [B,A]; field_simp; ring
  have eqD : d = p^3*D+3*h*p*B+j*A := by dsimp [D,B,A]; field_simp; ring
  have hA : |A| ≤ M*w/V := ha
  have hB : |B| ≤ M*w/V^2 := hb
  have hD : |D| ≤ M*w/V^3 := hd
  have hpAbs : |p| ≤ 1 := by rwa [abs_of_pos hp]
  have hp2 : |p|^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg p) hpAbs 2
  have hp3 : |p|^3 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg p) hpAbs 3
  refine ⟨?_,?_,?_⟩
  · rw [eqA,abs_mul]
    simpa only [one_mul] using mul_le_mul hpAbs hA (abs_nonneg _) zero_le_one
  · rw [eqB]
    calc
      _ ≤ |p|^2 * |B| + |h| * |A| := by
        have ht := abs_add_le (p^2*B) (h*A)
        rwa [abs_mul (p^2),abs_mul h,abs_pow] at ht
      _ ≤ 1*(M*w/V^2)+(R/V)*(M*w/V) := by gcongr
      _ = _ := by field_simp
  · rw [eqD]
    have h1 := abs_add_le (p^3*D) (3*h*p*B)
    have h2 := abs_add_le (p^3*D+3*h*p*B) (j*A)
    rw [abs_mul (p^3),abs_mul (3*h*p),abs_mul (3*h),abs_mul (3:ℝ),abs_pow,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)] at h1
    rw [abs_mul j] at h2
    calc
      _ ≤ |p|^3 * |D| + 3*|h| * |p| * |B| + |j| * |A| := by linarith only [h1,h2]
      _ ≤ 1*(M*w/V^3)+3*(R/V)*1*(M*w/V^2)+(R/V^2)*(M*w/V) := by gcongr
      _ = _ := by field_simp <;> ring

end CriticalCollapse.RiEps
