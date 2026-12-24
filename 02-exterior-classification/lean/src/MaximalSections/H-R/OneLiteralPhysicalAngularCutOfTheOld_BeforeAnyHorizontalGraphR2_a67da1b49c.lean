import C30RTod5TheMatchedPhysicalClockPaysTheUnchangedOriginalInverseTimeSlotR6

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The angular form of the old (s=1) artificial cap needs no limiting
horizon or Ernst normalization. Its real positive angular metric
can be read at one exact time-zero slice of the true original
stationary end, then held constant in the cap's radial coordinate. -/
theorem c30rTod5_the_literal_clock_zero_angular_writer_has_positive_original_screen_before_any_maximal_or_horizontal_graph
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (H:ClassificationInput (M:=M) (S:=S))(t:M→ℝ)
    (ms:ContMDiffOn STModel RModel ∞ t H.outside)
    (future:∀p∈H.outside,∀v:TVec p,FutureCausal H.g H.timeDirection p v→
       0<actualStationaryRealTangent (mfderiv STModel RModel t p v))
    (J:E→M)(O:Set E)(Oo:IsOpen O)
    (W:ContMDiffOn 𝓘(ℝ,E) STModel ∞ J O)(actual:MapsTo J O H.outside)
    (zero:∀x∈O,t (J x)=0)
    (imm:∀x∈O,Injective (mfderiv 𝓘(ℝ,E) STModel J x))
    (x:E)(hx:x∈O):
    let V:=mfderiv 𝓘(ℝ,E) STModel J x
    let γ:=fun u v:E=>H.g (J x) (V u) (V v)
    (∀u v,γ u v=γ v u) ∧ ∀v,v≠0→0<γ v v :=by
  intro V γ
  have p:=actual hx
  have D₀:MDifferentiableAt STModel RModel t (J x):=
    (ms.contMDiffAt (H.actualOutside_isOpen.mem_nhds p)).mdifferentiableAt (by simp)
  have D₁:MDifferentiableAt 𝓘(ℝ,E) STModel J x:=
    (W.contMDiffAt (Oo.mem_nhds hx)).mdifferentiableAt (by simp)
  have e:t∘J=ᶠ[𝓝 x](fun _:E=>(0:ℝ)):=by
    filter_upwards [Oo.mem_nhds hx] with y h
    exact zero y h
  have dt(v:E):mfderiv STModel RModel t (J x) (V v)=0:=by
    have d:=mfderiv_comp_apply (I:=𝓘(ℝ,E)) (I':=STModel) (I'':=RModel) x D₀ D₁ v
    rw [e.mfderiv_eq] at d
    simpa only [mfderiv_const,ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,map_zero] using d.symm
  constructor
  · intro u v
    obtain ⟨A,iso⟩:=H.lorentz (J x)
    change H.g (J x) (V u) (V v)=H.g (J x) (V v) (V u)
    rw [iso (V u) (V v),iso (V v) (V u)]
    simp only [mul_comm]
  · intro v vn
    let z:=V v
    have zn:z≠0:=fun h=>vn (imm x hx (h.trans V.map_zero.symm))
    change 0<H.g (J x) z z
    by_contra! N
    have notPerp:H.g (J x) z (H.timeDirection (J x))≠0:=by
      intro eq
      exact (not_lt_of_ge N) (actualTimelikeOrthogonalPositive H.g H.lorentz (J x)
        (H.timeDirection (J x)) z (H.timelike_direction _) eq zn)
    by_cases dir:H.g (J x) z (H.timeDirection (J x))<0
    · have P:=future _ p z ⟨N,dir⟩
      change 0<actualStationaryRealTangent (mfderiv STModel RModel t (J x) (V v)) at P
      rw [dt] at P
      exact (lt_irrefl (0:ℝ)) P
    · have pos:0<H.g (J x) z (H.timeDirection (J x)):=
        lt_of_le_of_ne (le_of_not_gt dir) notPerp.symm
      have Z:FutureCausal H.g H.timeDirection (J x) (-z):=by
        constructor
        · simpa only [map_neg,_root_.neg_apply,neg_neg] using N
        · simpa only [map_neg,_root_.neg_apply,neg_lt_zero] using pos
      have P:=future _ p (-z) Z
      change 0<actualStationaryRealTangent (mfderiv STModel RModel t (J x) (-(V v))) at P
      rw [map_neg,dt,neg_zero] at P
      exact (lt_irrefl (0:ℝ)) P

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_literal_clock_zero_angular_writer_has_positive_original_screen_before_any_maximal_or_horizontal_graph
