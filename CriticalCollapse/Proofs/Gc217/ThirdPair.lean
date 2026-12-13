module

public import CriticalCollapse.Proofs.Gc217.ThirdCore

@[expose] public section

/-!
# Pointwise increment of `Ψ‴` (CTX-GC(a))

Source: L.684-688; notation as in `ThirdCore`.
-/

namespace CriticalCollapse.Gc217

/-- CTX-GC(a), pointwise increment step for `Ψ‴`: there is
`M = M(K,G)` such that the increment of `Ψ‴` between two points is at most
`M(1 + sA + sB + hA + hB) t`, given the three cone identities at both points, the step-0 bounds,
the sup bounds `sA`, `sB` of `g₀‴`, `g_c‴∘Ψ`, the Lipschitz increments (`d = |x−y| ≤ t`) of
`Ψ′`, `g₀′`, `Ψ″` (with the sup bound of `Ψ‴` from `psiThird_sup_core`) and `g_c″∘Ψ`, and the
Holder increments (`t = |x−y|^β`) of `g₀‴` and `g_c‴∘Ψ`. -/
theorem psiThird_pair_core (K G : ℝ) (hK : 0 < K) (hG : 0 ≤ G) :
    ∃ M : ℝ, 0 < M ∧ ∀ {sA sB hA hB d t p1x p1y p2x p2y p3x p3y ex ey a1x a1y a2x a2y a3x a3y
      b2x b2y b3x b3y : ℝ},
      0 ≤ sA → 0 ≤ sB → 0 ≤ hA → 0 ≤ hB → 0 ≤ d → d ≤ t →
      (2/K ≤ p1x ∧ p1x ≤ 2*K) → (2/K ≤ p1y ∧ p1y ≤ 2*K) → |p2x| ≤ 2*G → |p2y| ≤ 2*G →
      (K⁻¹ ≤ a1x ∧ a1x ≤ K) → (K⁻¹ ≤ a1y ∧ a1y ≤ K) → |a2x| ≤ G → |a2y| ≤ G →
      |a3y| ≤ sA → |b3x| ≤ sB → |b3y| ≤ sB →
      ex*p1x = a1x → ey*p1y = a1y →
      ex*p2x = a2x - b2x*p1x^2 → ey*p2y = a2y - b2y*p1y^2 →
      ex*p3x = a3x - b3x*p1x^3 - 3*b2x*p1x*p2x → ey*p3y = a3y - b3y*p1y^3 - 3*b2y*p1y*p2y →
      |p1x - p1y| ≤ 2*G*d → |a1x - a1y| ≤ G*d →
      |p2x - p2y| ≤ 2*K^2*(sA + 8*K^3*sB + 12*K*G*(K^2*(G + K^2*G)/4))*d →
      |b2x - b2y| ≤ sB*(2*K)*d →
      |a3x - a3y| ≤ hA*t → |b3x - b3y| ≤ hB*(1+2*K)*t →
      |p3x - p3y| ≤ M*(1 + sA + sB + hA + hB)*t := by
  obtain ⟨SB, hSB⟩ : ∃ SB : ℝ, SB = K^2*(G + K^2*G)/4 := ⟨_, rfl⟩
  obtain ⟨LE, hLE⟩ : ∃ LE : ℝ, LE = (K/2)*(G + K^2/2*(2*G)) := ⟨_, rfl⟩
  have hSB0 : 0 ≤ SB := by rw [hSB]; positivity
  have hLE0 : 0 ≤ LE := by rw [hLE]; positivity
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, s0 = 2*K^2*(12*K*G*SB) := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1 : ℝ, s1 = 2*K^2 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2 : ℝ, s2 = 2*K^2*(8*K^3) := ⟨_, rfl⟩
  have hs00 : 0 ≤ s0 := by rw [hs0]; positivity
  have hs10 : 0 ≤ s1 := by rw [hs1]; positivity
  have hs20 : 0 ≤ s2 := by rw [hs2]; positivity
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℝ, k0 = 3*(SB*(2*K*s0 + 4*G^2)) + s0*LE := ⟨_, rfl⟩
  obtain ⟨kA, hkA⟩ : ∃ kA : ℝ, kA = 3*(SB*(2*K*s1)) + s1*LE := ⟨_, rfl⟩
  obtain ⟨kB, hkB⟩ : ∃ kB : ℝ, kB = 3*(8*K^2*G + SB*(2*K*s2)) + 24*K^2*G + s2*LE := ⟨_, rfl⟩
  obtain ⟨kH, hkH⟩ : ∃ kH : ℝ, kH = 8*K^3*(1+2*K) := ⟨_, rfl⟩
  have hk00 : 0 ≤ k0 := by rw [hk0]; positivity
  have hkA0 : 0 ≤ kA := by rw [hkA]; positivity
  have hkB0 : 0 ≤ kB := by rw [hkB]; positivity
  have hkH0 : 0 ≤ kH := by rw [hkH]; positivity
  refine ⟨2*K^2*(1 + k0 + kA + kB + kH), by positivity, ?_⟩
  intro sA sB hA hB d t p1x p1y p2x p2y p3x p3y ex ey a1x a1y a2x a2y a3x a3y b2x b2y b3x b3y
    hsA hsB hA0 hB0 hd0 hdt hp1x hp1y hp2x hp2y ha1x ha1y ha2x ha2y ha3y hb3x hb3y
    hI1x hI1y hI2x hI2y hI3x hI3y hΔp1 hΔa1 hΔp2 hΔb2 hΔa3 hΔb3
  have hS : 2*K^2*(sA + 8*K^3*sB + 12*K*G*(K^2*(G + K^2*G)/4)) = s0 + s1*sA + s2*sB := by
    rw [hs0, hs1, hs2, hSB]; ring
  rw [hS] at hΔp2
  obtain ⟨hexlo, -, hb2x⟩ := cone_pointwise_bounds hK hp1x hp2x ha1x ha2x hI1x hI2x
  rw [← hSB] at hb2x
  have hp3y := psiThird_sup_core hK hG hp1y hp2y ha1y ha2y ha3y hb3y hI1y hI2y hI3y
  rw [hS] at hp3y
  have h2K : 0 < 2/K := by positivity
  have hΔe := e_lipschitz_core hK hp1x.1 hp1y ha1y hI1x hI1y hΔp1 hΔa1
  rw [← hLE] at hΔe
  have hq := quotient_pair (Sx := p3x) (Sy := p3y) (Ex := ex) (Ey := ey)
    (Ax := a3x - 3*b2x*p1x*p2x) (Ay := a3y - 3*b2y*p1y*p2y)
    (Bx := b3x) (By := b3y) (Px := p1x^3) (Py := p1y^3)
    (by positivity : (0:ℝ) < (2*K^2)⁻¹) hexlo (by linear_combination hI3x)
    (by linear_combination hI3y)
  rw [inv_inv] at hq
  have hbr := third_bracket (a3x := a3x) (a3y := a3y) hK hG hSB0
    (by positivity : (0:ℝ) ≤ s0 + s1*sA + s2*sB) hsB hd0
    ⟨h2K.trans_le hp1x.1, hp1x.2⟩ ⟨h2K.trans_le hp1y.1, hp1y.2⟩ hp2y hb2x hb3x hp3y
    hΔp1 hΔp2 hΔb2 hΔe hΔa3 hΔb3
  have hfin := third_final_arith hk0 hkA hkB hkH hk00 hkA0 hkB0 hkH0 hsA hsB hA0 hB0 hd0 hdt hbr
  calc |p3x - p3y| ≤ 2*K^2*(|(a3x - 3*b2x*p1x*p2x) - (a3y - 3*b2y*p1y*p2y)| +
        |b3x| * |p1x^3 - p1y^3| + |p1y^3| * |b3x - b3y| + |p3y| * |ex - ey|) := hq
    _ ≤ 2*K^2*((1 + k0 + kA + kB + kH)*(1 + sA + sB + hA + hB)*t) := by gcongr
    _ = 2*K^2*(1 + k0 + kA + kB + kH)*(1 + sA + sB + hA + hB)*t := by ring

end CriticalCollapse.Gc217
