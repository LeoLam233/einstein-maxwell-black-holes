import TOD4_S1_ACTUAL_NEW_SMOOTH_GRAPH_TWO_PHYSICAL_CORNER_ROOTS_R3

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- In the actual corner coordinates induced on one smooth
new graph, the exterior half above the maximum of the two
real zero roots has a single connected local germ. Every
point of the maximum graph is approached by that same germ.
The roots may cross; no differentiability of their maximum
is needed for this connectedness or edge statement. -/
theorem actualS1_true_two_signed_roots_have_one_connected_exterior_room_and_the_same_maximum_edge
    {Y : Type*} [TopologicalSpace Y] (V : Set Y) (VC : IsPreconnected V)
    (a b : Y→ℝ) (aC : ContinuousOn a V) (bC : ContinuousOn b V)
    (r : ℝ) (above : ∀ y∈V,max (a y) (b y)<r) :
    let m := fun y=>max (a y) (b y)
    let W : Set (Y×ℝ) := {q | q.1∈V ∧ m q.1<q.2∧q.2<r}
    IsPreconnected W ∧ ∀ y∈V,(y,m y)∈closure W := by
  intro m W
  let F : Y×ℝ→Y×ℝ := fun q=>(q.1,m q.1+q.2*(r-m q.1))
  have MC : ContinuousOn m V := by
    have ab : ContinuousOn (fun y=>|a y-b y|) V := continuous_abs.comp_continuousOn (aC.sub bC)
    have c : ContinuousOn (fun y=>(a y+b y+|a y-b y|)*(1/2)) V :=
      ((aC.add bC).add ab).mul continuousOn_const
    refine c.congr (fun y _=>?_ )
    change m y=(a y+b y+|a y-b y|)*(1/2)
    change max (a y) (b y)=_
    rcases le_total (a y) (b y) with H|H
    · rw [max_eq_right H,abs_of_nonpos (sub_nonpos.mpr H)]
      ring
    · rw [max_eq_left H,abs_of_nonneg (sub_nonneg.mpr H)]
      ring
  let J : Set ℝ := Ioo (0:ℝ) 1
  let U := V×ˢJ
  have read (q : Y×ℝ) (Q : q ∈ U) : F q∈W := by
    have D : 0<r-m q.1 := sub_pos.mpr (above _ Q.1)
    have h : q.2∈Ioo (0:ℝ) 1 := Q.2
    have L := mul_pos h.1 D
    have R := mul_lt_mul_of_pos_right h.2 D
    change q.1∈V∧m q.1<m q.1+q.2*(r-m q.1)∧m q.1+q.2*(r-m q.1)<r
    exact ⟨Q.1,by linarith only [L],by linarith only [R]⟩
  have eq : F '' U=W := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨q,Q,rfl⟩
      exact read q Q
    · rintro ⟨y,z⟩ ⟨Y,L,R⟩
      change m y<z at L
      change z<r at R
      have D : 0<r-m y := sub_pos.mpr (above y Y)
      let t := (z-m y)/(r-m y)
      have T : t∈J := ⟨div_pos (sub_pos.mpr L) D,(div_lt_one D).mpr (by linarith only [R])⟩
      refine ⟨(y,t),⟨Y,T⟩,Prod.ext rfl ?_⟩
      change m y+(z-m y)/(r-m y)*(r-m y)=z
      rw [div_mul_cancel₀ _ D.ne']
      linarith
  have AU : ContinuousOn (fun q : Y×ℝ=>m q.1) U :=
    MC.comp continuous_fst.continuousOn (fun _ Q=>Q.1)
  have FU : ContinuousOn F U :=
    continuous_fst.continuousOn.prodMk
      (AU.add (continuous_snd.continuousOn.mul (continuousOn_const.sub AU)))
  refine ⟨eq ▸ (VC.prod (convex_Ioo (0:ℝ) 1).isPreconnected).image F FU,?_⟩
  intro y yV
  let f : ℝ→Y×ℝ := fun t=>(y,m y+t*(r-m y))
  have fC : Continuous f := continuous_const.prodMk
    (continuous_const.add (continuous_id.mul continuous_const))
  have f₀ : f 0=(y,m y) := by simp [f]
  have J₀ : (0:ℝ)∈closure J := by
    change (0:ℝ)∈closure (Ioo 0 1)
    rw [closure_Ioo (show (0:ℝ)≠1 from zero_ne_one)]
    exact ⟨le_rfl,zero_le_one⟩
  have I : f '' J⊆W := by
    rintro _ ⟨t,T,rfl⟩
    exact read (y,t) ⟨yV,T⟩
  rw [←f₀]
  exact closure_mono I (image_closure_subset_closure_image fC ⟨0,J₀,rfl⟩)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_two_signed_roots_have_one_connected_exterior_room_and_the_same_maximum_edge

