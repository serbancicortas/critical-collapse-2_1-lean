module

public import CriticalCollapse.Proofs.Riia291.EnergyCalculus

@[expose] public section

namespace CriticalCollapse.Riia291

/-- Weighted source error in the (u,V) chart, arXiv v1 L.1539–1550, L.1638–1652.
Here F=|V|^(2n−1)Fa, a is the incoming radius-coefficient difference,
b=|V|^(2n−1) times the outgoing difference, theta=partialV phi_a in this chart,
eta=partialU phi_a, and eU/eV are the two derivatives of psi. The factor (2n)⁻¹
comes from partialV=2n|V|^(2n−1)partialv. Thus this is |V|^(2n−1)Err. -/
noncomputable def chartError (n : ℕ) (F a b theta eta eU eV : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => -F q - (2 * (n : ℝ))⁻¹ * a q * (eV q + theta q) - b q * (eU q + eta q)

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1697–1711, L.1659–1675): the five source
pieces of the weighted error, with the scalar and radius predecessor bounds
inserted. This is a scalar algebra lemma; it asserts no extra field premise. -/
lemma chartError_pointwise_bound {n : ℕ} (hn : 4 ≤ n) {x y c L F a b theta eta eU eV : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hL : 0 ≤ L)
    (hF : |F| ≤ L * (x ^ (1 / 2 - alphaC c) * y ^ ((n : ℝ) - 1) + x ^ (c ^ 2)))
    (ha : |a| ≤ L * x ^ (c ^ 2))
    (hb : |b| ≤ L * x ^ (1 - alphaC c) * (y ^ (2 * (n : ℝ) - 1) + x ^ (c ^ 2 + 2)))
    (htheta : |theta| ≤ L * x ^ (-(1 / 2) : ℝ) * y ^ ((n : ℝ) - 1))
    (heta : |eta| ≤ L * x ^ (-1 : ℝ)) :
    |-F - (2 * (n : ℝ))⁻¹ * a * (eV + theta) - b * (eU + eta)| ≤
      L * (x ^ (1 / 2 - alphaC c) * y ^ ((n : ℝ) - 1) + x ^ (c ^ 2)) +
      L * x ^ (c ^ 2) * |eV| +
      L ^ 2 * x ^ (c ^ 2 - 1 / 2) * y ^ ((n : ℝ) - 1) +
      L * (x ^ (1 - alphaC c) * (y ^ (2 * (n : ℝ) - 1) + x ^ (c ^ 2 + 2))) * |eU| +
      L ^ 2 * (x ^ (-alphaC c) * y ^ (2 * (n : ℝ) - 1) + x ^ (c ^ 2 + 2 - alphaC c)) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : 0 ≤ (2 * (n : ℝ))⁻¹ := by positivity
  have hk1 : (2 * (n : ℝ))⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 (by linarith)
  have hA : |(2 * (n : ℝ))⁻¹ * a * (eV + theta)| ≤ |a| * (|eV| + |theta|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hk0]
    calc
      _ ≤ ((2 * (n : ℝ))⁻¹ * |a|) * (|eV| + |theta|) :=
        mul_le_mul_of_nonneg_left (abs_add_le eV theta) (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hk1 (abs_nonneg a)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ |eV| + |theta|)
  have hB : |b * (eU + eta)| ≤ |b| * (|eU| + |eta|) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_add_le eU eta) (abs_nonneg b)
  have hbase : |-F - (2 * (n : ℝ))⁻¹ * a * (eV + theta) - b * (eU + eta)| ≤
      |F| + |a| * (|eV| + |theta|) + |b| * (|eU| + |eta|) := by
    have hsub (s t : ℝ) : |s - t| ≤ |s| + |t| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le s 0 t
    have htri := (hsub (-F - (2 * (n : ℝ))⁻¹ * a * (eV + theta)) (b * (eU + eta))).trans
      (add_le_add (hsub (-F) ((2 * (n : ℝ))⁻¹ * a * (eV + theta))) le_rfl)
    rw [abs_neg] at htri
    exact htri.trans (add_le_add (add_le_add le_rfl hA) hB)
  have hAp := mul_le_mul ha (add_le_add le_rfl htheta)
    (by positivity : 0 ≤ |eV| + |theta|) (by positivity : 0 ≤ L * x ^ (c ^ 2))
  have hBp := mul_le_mul hb (add_le_add le_rfl heta)
    (by positivity : 0 ≤ |eU| + |eta|)
    (by positivity : 0 ≤ L * x ^ (1 - alphaC c) * (y ^ (2 * (n : ℝ) - 1) + x ^ (c ^ 2 + 2)))
  have hθ : x ^ (c ^ 2) * x ^ (-(1 / 2) : ℝ) = x ^ (c ^ 2 - 1 / 2) := by
    rw [← Real.rpow_add hx]
    congr 1
  have hη₁ : x ^ (1 - alphaC c) * x ^ (-1 : ℝ) = x ^ (-alphaC c) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hη₂ : x ^ (1 - alphaC c) * x ^ (c ^ 2 + 2) * x ^ (-1 : ℝ) =
      x ^ (c ^ 2 + 2 - alphaC c) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  calc
    _ ≤ L * (x ^ (1 / 2 - alphaC c) * y ^ ((n : ℝ) - 1) + x ^ (c ^ 2)) +
        (L * x ^ (c ^ 2)) * (|eV| + L * x ^ (-(1 / 2) : ℝ) * y ^ ((n : ℝ) - 1)) +
        (L * x ^ (1 - alphaC c) * (y ^ (2 * (n : ℝ) - 1) + x ^ (c ^ 2 + 2))) *
          (|eU| + L * x ^ (-1 : ℝ)) := hbase.trans (add_le_add (add_le_add hF hAp) hBp)
    _ = L * (x ^ (1 / 2 - alphaC c) * y ^ ((n : ℝ) - 1) + x ^ (c ^ 2)) +
        L * x ^ (c ^ 2) * |eV| + L ^ 2 * (x ^ (c ^ 2) * x ^ (-(1 / 2) : ℝ)) * y ^ ((n : ℝ) - 1) +
        L * (x ^ (1 - alphaC c) * (y ^ (2 * (n : ℝ) - 1) + x ^ (c ^ 2 + 2))) * |eU| +
        L ^ 2 * ((x ^ (1 - alphaC c) * x ^ (-1 : ℝ)) * y ^ (2 * (n : ℝ) - 1) +
          (x ^ (1 - alphaC c) * x ^ (c ^ 2 + 2) * x ^ (-1 : ℝ))) := by ring
    _ = _ := by rw [hθ, hη₁, hη₂]

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1543–1545): continuity of the weighted source error
from continuity of its seven source ingredients. -/
lemma chartError_continuousOn {n : ℕ} {D : Set (ℝ × ℝ)}
    {F a b theta eta eU eV : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F D) (ha : ContinuousOn a D) (hb : ContinuousOn b D)
    (htheta : ContinuousOn theta D) (heta : ContinuousOn eta D)
    (heU : ContinuousOn eU D) (heV : ContinuousOn eV D) :
    ContinuousOn (chartError n F a b theta eta eU eV) D :=
  (hF.neg.sub ((continuousOn_const.mul ha).mul (heV.add htheta))).sub (hb.mul (heU.add heta))

end CriticalCollapse.Riia291
