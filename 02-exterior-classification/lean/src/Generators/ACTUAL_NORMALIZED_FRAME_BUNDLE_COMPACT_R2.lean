import TOD6_HORIZON_GENERATOR_ACTUAL_NORMALIZED_SCREEN_POSITIVE
import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_SCREEN_LOWER_R3
import TOD6_HORIZON_GENERATOR_FRAME_SET_COMPACT_R3

open Set
namespace EMClassification
noncomputable section
theorem horizon_generator_actual_normalized_frame_bundle_compact
    {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X} (hA : IsCompact A)
    (B : X → ChartBilinear) (k : X → SpaceTimeModel)
    (lam : X → SpaceTimeModel →L[ℝ] ℝ)
    (hLam : Continuous (fun p : X × SpaceTimeModel => lam p.1 p.2))
    (hKl : Continuous (fun p : X × SpaceTimeModel => B p.1 (k p.1) p.2))
    (hB : Continuous (fun p : X × SpaceTimeModel × SpaceTimeModel => B p.1 p.2.1 p.2.2))
    (hdata : ∀ x ∈ A, (∀ u v, B x u v = B x v u) ∧
      B x (k x) (k x) = 0 ∧ lam x (k x) = 1 ∧
        (∃ t, B x (k x) t ≠ 0) ∧ ∃ U V, LightScreen (B x) (k x) U V) :
    IsCompact (horizonGeneratorOrthonormalFrameSet A
      (fun p => lam p.1 p.2) (fun p => B p.1 (k p.1) p.2)
      (fun x u v => B x u v)) := by
  have hdiag : Continuous (fun p : X × SpaceTimeModel => B p.1 p.2 p.2) :=
    hB.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))
  have hlin (x : X) (c : ℝ) (v : SpaceTimeModel) :
      lam x (c • v) = c * lam x v ∧ B x (k x) (c • v) = c * B x (k x) v := by
    simp only [map_smul,smul_eq_mul,and_self]
  have hPos (x : X) (hx : x ∈ A) (v : SpaceTimeModel) (hl : lam x v = 0)
      (ht : B x (k x) v = 0) (hv : v ≠ 0) : 0 < B x v v := by
    obtain ⟨hs,hk,hLamUnit,⟨t,ht'⟩,U,V,hFr⟩ := hdata x hx
    exact hFr.actual_normalized_complement_positive hs hk ht' (lam x) hLamUnit ht hl hv
  obtain ⟨c,hc,hcA⟩ := horizon_generator_uniform_screen_lower A hA B
    (fun p => lam p.1 p.2) (fun p => B p.1 (k p.1) p.2) hLam hKl hdiag hlin hPos
  exact horizon_generator_orthonormal_frame_set_compact hA
    (fun p => lam p.1 p.2) (fun p => B p.1 (k p.1) p.2)
    (fun x u v => B x u v) hLam hKl hB hc hcA

end
end EMClassification
#print axioms EMClassification.horizon_generator_actual_normalized_frame_bundle_compact