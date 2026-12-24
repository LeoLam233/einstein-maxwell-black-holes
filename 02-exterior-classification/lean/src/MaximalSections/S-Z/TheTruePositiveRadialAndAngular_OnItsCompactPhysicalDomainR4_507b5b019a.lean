import C30RTod5TheActualRectangularRindlerComparisonWallsNeedNoArtificialBoundaryAngleForTheirOneSameMaximalGraphR3

namespace EMClassification.Tod4
open Set Function
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceModel

def c30rTod5FiniteComparisonLog (R:ℝ)(x:E):ℝ :=
  Real.log (max (Real.exp (-R-1)) (x 0))

/-- The lower logarithm clamp is placed strictly outside the true
positive-radius box. The Euclidean rectangle retracts onto itself by
a continuous interval clamp. In the actual box and its interior this
changes neither the original height nor the actual graph angles. -/
theorem c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box
    (R A:ℝ)(Rp:0<R)(Ap:0<A):
    let ℓ:=c30rTod5FiniteComparisonLog R
    let K:={x:E| |ℓ x|≤R ∧ |x 1|≤A ∧ |x 2|≤A}
    ∃ P:E→E, IsCompact K ∧ Continuous ℓ ∧
      Continuous P ∧ (∀x,P x∈K) ∧ EqOn P id K ∧
      (∀x:E,x∈K↔x 0∈Icc (Real.exp (-R)) (Real.exp R) ∧ x 1∈Icc (-A) A ∧ x 2∈Icc (-A) A) ∧
      (∀x∈K,ℓ x=Real.log (x 0)) ∧
      ∀u v:E→ℝ,ContinuousOn u K→ContinuousOn v K→
        Continuous (u∘P) ∧ Continuous (v∘P) ∧ EqOn (u∘P) u K ∧ EqOn (v∘P) v K:=by
  intro ℓ K
  let lo (i:Ix3):ℝ:= if i=0 then Real.exp (-R) else -A
  let hi (i:Ix3):ℝ:= if i=0 then Real.exp R else A
  have hlo(i:Ix3):lo i≤hi i:=by
    by_cases h:i=0
    · simpa only [lo,hi,h,if_true] using (Real.exp_le_exp.mpr (show -R≤R by linarith only [Rp]))
    · simpa only [lo,hi,h,if_false] using (show -A≤A by linarith only [Ap])
  have lower:Real.exp (-R-1)<Real.exp (-R):=Real.exp_lt_exp.mpr (by linarith)
  have ℓc:Continuous ℓ:=by
    let S:E→ℝ:=fun x=>max (Real.exp (-R-1)) (x 0)
    have Sc:Continuous S:=continuous_const.max (show E→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) 0).continuous
    change Continuous (Real.log ∘ S)
    apply continuous_iff_continuousAt.mpr
    intro x
    have q:S x≠0:=ne_of_gt ((Real.exp_pos (-R-1)).trans_le (le_max_left _ (x 0)))
    exact (Real.continuousAt_log q).comp Sc.continuousAt
  have xr(x:E):|ℓ x|≤R↔x 0∈Icc (Real.exp (-R)) (Real.exp R):=by
    have p:0<max (Real.exp (-R-1)) (x 0):=(Real.exp_pos _).trans_le (le_max_left _ _)
    change |Real.log (max (Real.exp (-R-1)) (x 0))|≤R↔_
    rw [abs_le,Real.le_log_iff_exp_le p,Real.log_le_iff_le_exp p]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨(le_max_iff.mp h).resolve_left (not_le.mpr lower),(le_max_right _ _).trans k⟩
    · intro h
      exact ⟨h.1.trans (le_max_right _ _),max_le ((lower.le.trans h.1).trans h.2) h.2⟩
  have sz(x:E):x∈K↔x 0∈Icc (Real.exp (-R)) (Real.exp R) ∧ x 1∈Icc (-A) A ∧ x 2∈Icc (-A) A:=by
    change (|ℓ x|≤R ∧ |x 1|≤A ∧ |x 2|≤A)↔_
    rw [xr,abs_le,abs_le]
    rfl
  have read (x:E):x∈K↔∀i:Ix3,x i∈Icc (lo i) (hi i):=by
    rw [sz]
    constructor
    · intro h i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    · intro h
      exact ⟨h 0,h 1,h 2⟩
  let P:E→E:=fun x=>WithLp.toLp 2 (fun i:Ix3=>max (lo i) (min (hi i) (x i)))
  have Pc:Continuous P:=
    (PiLp.continuous_toLp 2 (fun _ : Ix3=>ℝ)).comp (continuous_pi (fun i=>
      continuous_const.max (continuous_const.min (show E→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) i).continuous)))
  have inK (x:E):P x∈K:=(read (P x)).mpr (fun i=>by
    change _≤max (lo i) (min (hi i) (x i)) ∧ max (lo i) (min (hi i) (x i))≤_
    exact ⟨le_max_left _ _,max_le (hlo i) (min_le_left _ _)⟩)
  have fix : EqOn P id K:=by
    intro x h
    apply PiLp.ext
    intro i
    have H:=(read x).mp h i
    change max (lo i) (min (hi i) (x i))=x i
    rw [min_eq_right H.2,max_eq_right H.1]
  have Kc:IsCompact K:=by
    let D:Ix3→Set ℝ:=fun i=>Icc (lo i) (hi i)
    have A:∀i,IsCompact (D i):=fun _=>isCompact_Icc
    have key: K=WithLp.toLp 2 '' (univ.pi D):=by
      ext x
      rw [read]
      constructor
      · intro h
        refine ⟨x.ofLp,mem_pi.mpr (fun i _=>h i),?_⟩
        rfl
      · rintro ⟨b,h,rfl⟩ i
        exact mem_pi.mp h i (mem_univ i)
    rw [key]
    exact (isCompact_univ_pi A).image (PiLp.continuous_toLp 2 (fun _ : Ix3=>ℝ))
  refine ⟨P,Kc,ℓc,Pc,inK,fix,sz,?_,?_⟩
  · intro x hx
    change Real.log (max (Real.exp (-R-1)) (x 0))=Real.log (x 0)
    rw [max_eq_right (lower.le.trans ((sz x).mp hx).1.1)]
  · intro u v uc vc
    exact ⟨continuousOn_univ.mp (uc.comp Pc.continuousOn (fun x _=>inK x)),
      continuousOn_univ.mp (vc.comp Pc.continuousOn (fun x _=>inK x)),
      fun x h=>congrArg u (fix h),fun x h=>congrArg v (fix h)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box
