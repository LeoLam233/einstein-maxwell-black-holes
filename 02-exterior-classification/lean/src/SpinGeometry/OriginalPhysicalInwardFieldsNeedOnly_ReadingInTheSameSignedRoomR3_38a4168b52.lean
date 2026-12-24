import integration_tod3.SpinActualTheSameLocalPhysicalMaxwellRepresentativesBuildAFiniteFixedInwardRoomFamilyOverTheTrueCompactSeamBand
import integration_tod3.SpinActualPhysicalTransitionChain

/-! The physical inward seed can be checked using the centred charts of
the actual positive graph, one at each real interior point. Read its
current in the chosen signed chart by one genuine Jacobian. The existing
coordinate law of the same divergence fields then pays every other
receiving chart; an additional positive-side field or overlap input is
not needed. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem the_same_smooth_inward_room_is_registered_in_all_physical_charts_by_its_centred_read_of_each_original_point
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (t : M→ℝ)
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (p : M) (W : Set SpaceModel) (Wo : IsOpen W) (Wp : A.chart p p∈W) (Wt : W⊆(A.chart p).target)
    (T₀ : SpaceModel→ℝ) (E₀ Z₀ : SpaceModel→Tangent)
    (Ts : ContDiffOn ℝ ∞ T₀ W)
    (Es : ∀ i,ContDiffOn ℝ ∞ (fun y=>E₀ y i) W)
    (Zs : ∀ i,ContDiffOn ℝ ∞ (fun y=>Z₀ y i) W)
    (read : ∀ q : U,q.val∈(A.chart p).source→ A.chart p q.val∈W→
      let y := A.chart q.val q.val
      let L := actualSpatialJacobian (A.transition q.val p) y
      T₀ (A.chart p q.val)=t q.val ∧
      L *ᵥ (E.vector q y).ofLp=E₀ (A.chart p q.val) ∧
      L *ᵥ (Z.vector q y).ofLp=Z₀ (A.chart p q.val)) :
    ∃ seed : ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t E Z p,
      seed.W=W ∧ seed.t₀=T₀ ∧ seed.E₀=E₀ ∧ seed.Z₀=Z₀ := by
  let C := A.restrictOpen U Uo
  let seed : ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t E Z p :=
    { W := W, openW := Wo, center := Wp, target := Wt, t₀ := T₀, E₀ := E₀, Z₀ := Z₀
      tSmooth := Ts, eSmooth := Es, zSmooth := Zs
      samePhysical := by
        intro x y hy F xp yp
        let q := (C.chart x).symm y
        have qA : q.val=(A.chart x.val).symm y := A.restrictOpenChart_inv_apply U Uo x y hy
        have qx : q∈(C.chart x).source := (C.chart x).map_target hy
        have qxA : q.val∈(A.chart x.val).source := A.restrictOpenChart_mem_ambient U Uo x q qx
        have qp : q.val∈(A.chart p).source := qA.symm ▸ xp
        have yq : C.chart x q=y := (C.chart x).right_inv hy
        have yA : A.chart x.val q.val=y :=
          (A.restrictOpenChart_apply U Uo x q).symm.trans yq
        have Fq : F y=A.chart p q.val := congrArg (A.chart p) qA.symm
        have qW : A.chart p q.val∈W := Fq ▸ yp
        let z := A.chart q.val q.val
        let Jq := actualSpatialJacobian (A.transition q.val p) z
        let Jx := actualSpatialJacobian (A.transition x.val q.val) y
        let JP := actualSpatialJacobian F y
        have zC : C.chart q q=z := A.restrictOpenChart_apply U Uo q q
        have germ : C.transition x q=ᶠ[𝓝 y] A.transition x.val q.val :=
          A.restrictOpen_transition_germ U Uo x q y hy
        have prod : JP=Jq*Jx := by
          have chain := A.transition_derivative_actual_triple qxA (A.memSource q.val) qp
          rw [yA] at chain
          exact chain
        have gram : C.metric x y=JP.transpose*A.metric p (F y)*JP := by
          have m := A.metricTransition x.val p q.val ⟨qxA,qp⟩
          rw [yA] at m
          exact m
        have ju : IsUnit JP.det := by
          apply isUnit_iff_ne_zero.mpr
          intro zero
          have d := congrArg Matrix.det gram
          rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,zero,zero_mul,zero_mul] at d
          exact (C.metricPositive x y hy).ne' d
        have transfer (V : RestActualSpatialDivergenceField C) :
            Jx *ᵥ (V.vector x y).ofLp=(V.vector q z).ofLp := by
          have ch := V.changes x q q ⟨qx,C.memSource q⟩
          rw [yq,zC,germ.fderiv_eq] at ch
          have h := actual_spatial_transfer_vector (fderiv ℝ (A.transition x.val q.val) y) (V.vector x y)
          rw [ch] at h
          exact h
        have pull (V : RestActualSpatialDivergenceField C) (v₀ : SpaceModel→Tangent)
            (eq : Jq *ᵥ (V.vector q z).ofLp=v₀ (A.chart p q.val)) :
            actualNativeSpatialVectorPull F v₀ y=(V.vector x y).ofLp := by
          change JP⁻¹ *ᵥ v₀ (F y)=(V.vector x y).ofLp
          have mv : Jq *ᵥ (Jx *ᵥ (V.vector x y).ofLp)=JP *ᵥ (V.vector x y).ofLp := by
            rw [prod,Matrix.mulVec_mulVec]
          rw [Fq,←eq,←transfer V,mv,Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ ju,Matrix.one_mulVec]
        obtain ⟨tt,ee,zz⟩ := read q qp qW
        refine ⟨?_,pull E E₀ ee,pull Z Z₀ zz⟩
        exact Fq.symm ▸ tt }
  exact ⟨seed,rfl,rfl,rfl,rfl⟩

#print axioms the_same_smooth_inward_room_is_registered_in_all_physical_charts_by_its_centred_read_of_each_original_point
end
end EMClassification.Tod3.SwitchedFlux
