import TOD6_HORIZON_ACTUAL_ORIGINAL_NULL_PHASE_CAUSAL_REACH_R2
import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_PHASE_FUTURE_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_EUCLIDEAN_SCREEN_TUBE_R3

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- An actual null unit phase cannot have its base path locally
in a spacelike corner chart. The curve and its derivative are
read from the same geometric parametrization of the real corner. -/
theorem ClassificationInput.original_unit_null_phase_not_spacelike_corner
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (K : Set M)
    (c : ℝ → M × SpaceTimeModel) (t : ℝ)
    (hn : H.OriginalNormalizedNullAt O c t) (hUnit : (⟨c t⟩ : OriginalHorizonPhase M)
      ∈ H.originalAuxUnitNullPhysicalPhase O K)
    (ι : HorizonPhysicalScreen → M) (w : ℝ → HorizonPhysicalScreen)
    (hw : DifferentiableAt ℝ w t)
    (hι : MDifferentiableAt 𝓘(ℝ,HorizonPhysicalScreen) STModel ι (w t))
    (hSpace : ∀ v : TVec (ι (w t)), v ∈ LinearMap.range
        (mfderiv 𝓘(ℝ,HorizonPhysicalScreen) STModel ι (w t)).toLinearMap →
      v ≠ 0 → 0 < H.g (ι (w t)) v v)
    (hEq : (Prod.fst ∘ c) =ᶠ[𝓝 t] (ι ∘ w)) : False := by
  let x := Prod.fst ∘ c
  obtain ⟨hd,hVel⟩ := H.original_normalized_null_actual_velocity O c t hn
  have hm : MDifferentiableAt RModel 𝓘(ℝ,HorizonPhysicalScreen) w t := hw.mdifferentiableAt
  have hDer := mfderiv_comp t hι hm
  have hV : (show SpaceTimeModel from (c t).2) =
      mfderiv 𝓘(ℝ,HorizonPhysicalScreen) STModel ι (w t)
        (mfderiv RModel 𝓘(ℝ,HorizonPhysicalScreen) w t (show TangentSpace RModel t from (1:ℝ))) := by
    exact hVel.symm.trans ((congrArg (fun F : ℝ →L[ℝ] SpaceTimeModel => F 1)
      (hEq.mfderiv_eq (I:=RModel) (I':=STModel))).trans
        (congrArg (fun F : ℝ →L[ℝ] SpaceTimeModel => F 1) hDer))
  have hN : H.g (c t).1 (c t).2 (c t).2 = 0 := hUnit.2.2.1
  have hF := (H.original_aux_unit_null_physical_phase_future O K ⟨c t⟩ hUnit).2
  have hNZ : (c t).2 ≠ 0 := by
    intro h
    have he : H.g (c t).1 (c t).2 (H.timeDirection (c t).1) = 0 :=
      (congrArg (fun u : TVec (c t).1 => H.g (c t).1 u (H.timeDirection (c t).1)) h).trans
        (congrArg (fun B : TVec (c t).1 →L[ℝ] ℝ => B (H.timeDirection (c t).1)) ((H.g (c t).1).map_zero))
    exact hF.ne he
  have hX : (c t).1 = ι (w t) := hEq.self_of_nhds
  have hp := hSpace (show TVec (ι (w t)) from (c t).2)
    ⟨mfderiv RModel 𝓘(ℝ,HorizonPhysicalScreen) w t (show TangentSpace RModel t from (1:ℝ)),hV.symm⟩ hNZ
  have he : H.g (c t).1 (c t).2 (c t).2 =
      H.g (ι (w t)) (show TVec (ι (w t)) from (c t).2) (show TVec (ι (w t)) from (c t).2) :=
    congrArg (fun x : M => H.g x (c t).2 (c t).2) hX
  exact (lt_irrefl (0:ℝ)) ((hN.symm.trans he).symm ▸ hp)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_unit_null_phase_not_spacelike_corner
