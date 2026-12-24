import TOD2_REALIZATION_ACTUAL_WRITTEN_PHYSICAL_PULL_BY_NATIVE_COLUMNS_R2

/-! Fix one original source chart throughout an actual open model
room. The inverse in each other preferred source chart agrees
literally there because all these charts read the same points. -/
namespace EMClassification.ConverseGlue
open Set Function Filter TopologicalSpace EMClassification.Tod3.ChartCovariance
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
local notation "E" => SpaceTimeModel

theorem actual_open_model_fixed_written_room_has_true_chart_Jacobian_and_tensors
    {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
    (U:Opens E) (f:U→M) (x:U) (p:M)
    (H:ContMDiff STModel STModel ∞ f) (Y:f x∈(extChartAt STModel p).source)
    (J:∀z:U,Bijective (mfderiv STModel STModel f z)) :
    let a:=extChartAt STModel x
    let e:=extChartAt STModel p
    let W:=e∘f∘a.symm
    ∃ O:Set E,IsOpen O∧x.val∈O∧O⊆a.target∧O⊆(U:Set E)∧ContDiffOn ℝ ∞ W O∧
      (∀z∈O,Bijective (fderiv ℝ W z))∧
      (∀(g:MetricField M) z,z∈O→∀i j,
        actualCoordinatePull W (coordTensor g p) z i j=
          g (f (a.symm z)) (mfderiv STModel STModel f (a.symm z) (eAxis i))
            (mfderiv STModel STModel f (a.symm z) (eAxis j))) := by
  intro a e W
  let O:=a.target∩(f∘a.symm) ⁻¹' e.source
  have OA : IsOpen a.target:=isOpen_extChartAt_target x
  have Oe : IsOpen e.source:=by rw [extChartAt_source];exact (chartAt E p).open_source
  have OO : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro z Z
    have N : ∀ᶠ w in 𝓝 z,w∈a.target:=OA.mem_nhds Z.1
    have A : ContinuousAt (a.symm:E→U) z:=
      (contMDiffOn_extChartAt_symm (I:=STModel) (n:=∞) x).continuousOn.continuousAt N
    have D : ContinuousAt (f∘a.symm) z := H.continuous.continuousAt.comp A
    exact N.and (D.eventually (Oe.mem_nhds Z.2))
  have X : x.val∈O := by
    have S:x∈a.source:=mem_extChartAt_source x
    have Ux : a x=x.val := actual_euclidean_open_subtype_forward_reads_the_original_value U x x
    exact ⟨Ux ▸ a.map_source S,by rw [Set.mem_preimage,Function.comp_apply,←Ux,a.left_inv S];exact Y⟩
  have inU (z:E) (Z:z∈O) : z∈(U:Set E) :=
    (actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns U x z Z.1 0).1 ▸
      (a.symm z).property
  have all (z:E) (Z:z∈O) :
      ContDiffAt ℝ ∞ W z ∧ Bijective (fderiv ℝ W z) ∧
      (∀(g:MetricField M) i j,
        actualCoordinatePull W (coordTensor g p) z i j=
          g (f (a.symm z)) (mfderiv STModel STModel f (a.symm z) (eAxis i))
            (mfderiv STModel STModel f (a.symm z) (eAxis j))) := by
    let q:=a.symm z
    let b:=extChartAt STModel q
    let Wq:=e∘f∘b.symm
    have Q : q.val=z:=(actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns U x z Z.1 0).1
    have bA : b q=q.val := actual_euclidean_open_subtype_forward_reads_the_original_value U q q
    have bZ:z∈b.target := (bA.trans Q) ▸ b.map_source (mem_extChartAt_source q)
    have Yq : f q∈e.source:=Z.2
    have Eq : W=ᶠ[𝓝 z]Wq := by
      have A₀ : ∀ᶠ y in 𝓝 z,y∈a.target:=OA.mem_nhds Z.1
      have B₀ : ∀ᶠ y in 𝓝 z,y∈b.target:=(isOpen_extChartAt_target q).mem_nhds bZ
      filter_upwards [A₀,B₀] with y A B
      have P₀: (a.symm y).val=y:=
        (actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns U x y A 0).1
      have P₁: (b.symm y).val=y:=
        (actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns U q y B 0).1
      exact congrArg (e∘f) (Subtype.ext (P₀.trans P₁.symm))
    obtain ⟨d,val,jac⟩:=actual_open_model_map_in_true_receiving_chart_has_exact_written_derivative U f q p H Yq
    have D₀ : ContDiffAt ℝ ∞ Wq z := Q ▸ d
    have JD : fderiv ℝ Wq z=(chartForward p (f q)).comp (mfderiv STModel STModel f q) :=
      congrArg (fderiv ℝ Wq) Q |>.symm.trans jac
    have Fv : Bijective (chartForward p (f q)) := by
      refine ⟨?_,fun v=>⟨chartBackward p (f q) v,chartForward_backward p (f q) Yq v⟩⟩
      intro u v h
      exact (chartBackward_forward p (f q) Yq u).symm.trans
        ((congrArg (chartBackward p (f q)) h).trans (chartBackward_forward p (f q) Yq v))
    refine ⟨D₀.congr_of_eventuallyEq Eq,?_,?_⟩
    · rw [Eq.fderiv_eq,JD]
      exact Fv.comp (J q)
    · intro g i j
      have T := actual_native_written_pull_has_exact_original_two_tangent_slots U f q p H Yq g i j
      have G : actualCoordinatePull W (coordTensor g p) z=
          actualCoordinatePull Wq (coordTensor g p) z := by
        unfold actualCoordinatePull
        rw [Eq.self_of_nhds,show actualChartJacobian W z=actualChartJacobian Wq z by
          unfold actualChartJacobian chartPartial
          ext m n
          have pEq : (fun x=>W x m)=ᶠ[𝓝 z]fun x=>Wq x m:=
            Eq.mono (fun _ h=>congrArg (fun p:E=>p m) h)
          change fderiv ℝ (fun x=>W x m) z (eAxis n)=fderiv ℝ (fun x=>Wq x m) z (eAxis n)
          rw [pEq.fderiv_eq]]
      rw [G]
      exact (congrArg (fun y:E=>actualCoordinatePull Wq (coordTensor g p) y i j) Q.symm).trans T
  exact ⟨O,OO,X,inter_subset_left,inU,fun z Z=>(all z Z).1.contDiffWithinAt,
    fun z Z=>(all z Z).2.1,fun g z Z=>(all z Z).2.2 g⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_open_model_fixed_written_room_has_true_chart_Jacobian_and_tensors
