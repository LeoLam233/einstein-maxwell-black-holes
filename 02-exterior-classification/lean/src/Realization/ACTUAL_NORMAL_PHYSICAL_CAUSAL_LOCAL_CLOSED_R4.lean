import TOD2_REALIZATION_ACTUAL_NORMAL_CONFINED_CAUSAL_WORD_LIMIT_R2
import GEODESIC_ACTUAL_NORMAL_PHYSICAL_R2
import INPUT_FOUNDATION

/-! Local closedness for limits of the real causal words, proved
inside the original metric chart with its exact normal geodesic.
The receiving arc is genuinely differentiable in the same physical
spacetime. There is no global hyperbolicity premise. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]

theorem actualNormal_log_causal_outside_word
    (g:MetricField M) (V:(x:M)→TVec x) (p:M) {D:Set M} {O:Set SpaceTimeModel}
    (ho:O⊆(extChartAt STModel p).target) (hD:∀x∈O,(extChartAt STModel p).symm x∈D)
    {z:SpaceTimeModel} {A:ActualChartIVP (coordTensor g p) O z}
    (B:ActualNormalBox A) (C:ChartCone (coordTensor g p) O (writtenTime V p))
    {x y:SpaceTimeModel} (hx:x∈Metric.ball z B.r) (hy:y∈Metric.ball z B.r)
    (h:ChartCausal (coordTensor g p) (writtenTime V p) x (B.log x y)) :
    CausalPieceIn g V D ⟨(extChartAt STModel p).symm x,hD x (B.point_mem hx)⟩
      ⟨(extChartAt STModel p).symm y,hD y (B.point_mem hy)⟩ := by
  let e:=extChartAt STModel p
  let c:=A.unitArc (x,B.log x y)
  let f:=fun t=>(c t).1
  let γ:=e.symm ∘ f
  have hI : Icc (0:ℝ) 1⊆Icc (-1:ℝ) 1 := Icc_subset_Icc (by norm_num) le_rfl
  have cg := A.unitArc_true (B.log_domain hx hy)
  have fo (t:ℝ) (T:t∈Icc (0:ℝ) 1) : f t∈O := (cg t (hI T)).1
  have Fc : ContinuousOn f (Icc (0:ℝ) 1) := fun t T=>
    (cg.position_jet (hI T)).continuousAt.continuousWithinAt
  have cl := B.causal_along C hx ((B.velocity_small hx hy).trans (half_lt_self B.δ_pos)) h
  have h0 : f 0=x := by simp [f,c,A.unitArc_zero]
  have h1 : f 1=y := (B.geodesic_to hx hy).2.1
  refine ⟨γ,congrArg e.symm h0,congrArg e.symm h1,fun t T=>hD _ (fo t T),
    (continuousOn_extChartAt_symm p).comp Fc (fun t T=>ho (fo t T)),?_⟩
  intro t T
  have ti := Ioo_subset_Icc_self T
  let v:= (c t).2
  have df : HasDerivAt f v t := cg.position_jet (hI ti)
  have Df : MDifferentiableAt RModel STModel f t := df.differentiableAt.mdifferentiableAt
  have De := mdifferentiableWithinAt_extChartAt_symm (I:=STModel) (x:=p) (ho (fo t ti))
  rw [show Set.range STModel=Set.univ from by simp [STModel],mdifferentiableWithinAt_univ] at De
  have eD : MDifferentiableAt STModel STModel e.symm (f t) := De
  have vD : mfderiv RModel STModel f t (show TangentSpace RModel t from (1:ℝ))=
      (show TangentSpace STModel (f t) from v) := by
    rw [mfderiv_eq_fderiv,df.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ v
  have Kd := congrArg (fun K : TangentSpace RModel t→L[ℝ]TVec (e.symm (f t))=>
      K (show TangentSpace RModel t from (1:ℝ))) (mfderiv_comp t eD Df)
  have dv : velocity γ t=mfderiv STModel STModel e.symm (f t) v :=
    Kd.trans (congrArg (mfderiv STModel STModel e.symm (f t)) vD)
  exact ⟨eD.comp t Df,dv.symm ▸ (chartCausal_iff g V p _ (ho (fo t ti)) _).mp (cl t ti)⟩

theorem actual_written_confined_causal_words_from_physical
    (g:MetricField M) (V:(x:M)→TVec x) (p:M) (U:Set SpaceTimeModel)
    {N:Set M} (sub:N⊆(extChartAt STModel p).source ∩ (extChartAt STModel p) ⁻¹' U)
    {x y:N} (R:CausalIn g V N x y) :
    Relation.ReflTransGen (ActualChartConfinedCausalPiece (coordTensor g p) (writtenTime V p) U)
      (extChartAt STModel p x.val) (extChartAt STModel p y.val) := by
  induction R with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ E ih =>
      obtain ⟨c,H,J,MC,CC,VC⟩ := E
      apply ih.tail
      refine ⟨(extChartAt STModel p) ∘ c,congrArg (extChartAt STModel p) H,
        congrArg (extChartAt STModel p) J,?_⟩
      exact actualChartCausalTrace g V p U c 0 1 (fun t T=>sub (MC T)) CC VC

theorem actual_original_normal_neighborhood_causal_word_limit
    (g:MetricField M) (hg:SmoothTwoTensor g) (hL:LorentzSignature g)
    (V:(x:M)→TVec x) (hV:ContinuousDirection V)
    (time:∀x,g x (V x) (V x)<0) (D:Set M) (hD:IsOpen D) (p:D) :
    ∃ N:Set M,IsOpen N ∧ p.val∈N ∧ ∃ sub:N⊆D,
      ∀x y:N,∀ f k:ℕ→N,Tendsto f atTop (𝓝 x)→Tendsto k atTop (𝓝 y)→
        (∀ᶠ i in atTop,CausalIn g V N (f i) (k i))→
        CausalIn g V D ⟨x.val,sub x.property⟩ ⟨y.val,sub y.property⟩ := by
  let P:=p.val
  let e:=extChartAt STModel P
  let z:=e P
  let O:=e.target ∩ e.symm ⁻¹' D
  have o : IsOpen O := (continuousOn_extChartAt_symm P).isOpen_inter_preimage
    (isOpen_extChartAt_target P) hD
  have ho : O⊆e.target := inter_subset_left
  have hp : P∈e.source := mem_extChartAt_source P
  have hz : z∈O := ⟨e.map_source hp,by change e.symm (e P)∈D;rw [e.left_inv hp];exact p.property⟩
  obtain ⟨A⟩ := actualChartIVP_exists g hg hL P O o ho z hz
  obtain ⟨B⟩ := A.normalBox_exists
  let U:=Metric.ball z B.r
  let N:=e.source ∩ e ⁻¹' U
  let pullD (x:SpaceTimeModel) (X:x∈O) : e.symm x∈D := X.2
  have sub (x:M) (X:x∈N) : x∈D := by
    have Z := pullD (e x) (B.point_mem X.2)
    rwa [e.left_inv X.1] at Z
  have enc : Continuous (fun x:N=>e x.val) :=
    continuousOn_iff_continuous_domRestrict.mp ((continuousOn_extChartAt P).mono
      (show N⊆e.source from inter_subset_left))
  have C := actualChartCone g hg hL V hV time P ho
  refine ⟨N,(continuousOn_extChartAt P).isOpen_inter_preimage (isOpen_extChartAt_source P)
    Metric.isOpen_ball,⟨hp,Metric.mem_ball_self B.r_pos⟩,fun x X=>sub x X,?_⟩
  intro x y f k F K J
  have H := B.confined_causal_word_limit_log C x.property.2 y.property.2 atTop
    (fun i=>e (f i).val) (fun i=>e (k i).val)
    (enc.continuousAt.tendsto.comp F) (enc.continuousAt.tendsto.comp K)
    (J.mono (fun i R=>⟨(f i).property.2,(k i).property.2,
      actual_written_confined_causal_words_from_physical g V P U (Subset.refl N) R⟩))
  have hx0 : (⟨e.symm (e x.val),pullD _ (B.point_mem x.property.2)⟩:D)=
      ⟨x.val,sub x.val x.property⟩ := Subtype.ext (e.left_inv x.property.1)
  have hy0 : (⟨e.symm (e y.val),pullD _ (B.point_mem y.property.2)⟩:D)=
      ⟨y.val,sub y.val y.property⟩ := Subtype.ext (e.left_inv y.property.1)
  rcases H with equal|Vlog
  · have e : x=y := Subtype.ext ((e.left_inv x.property.1).symm.trans (equal ▸ e.left_inv y.property.1))
    subst y
    exact Relation.ReflTransGen.refl
  · have Pxy := actualNormal_log_causal_outside_word g V P ho pullD B C x.property.2 y.property.2 Vlog
    rw [hx0,hy0] at Pxy
    exact Relation.ReflTransGen.single Pxy

end
end EMClassification
#print axioms EMClassification.actualNormal_log_causal_outside_word
#print axioms EMClassification.actual_written_confined_causal_words_from_physical
#print axioms EMClassification.actual_original_normal_neighborhood_causal_word_limit
