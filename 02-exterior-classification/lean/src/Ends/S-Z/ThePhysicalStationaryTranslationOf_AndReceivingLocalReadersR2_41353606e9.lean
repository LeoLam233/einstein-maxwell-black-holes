import C30RSeatEndsTheTwoSeamMatchedCompletedArmsAndTheirActualMaterialMiddleGlueOnTheOriginalCompactAngularLabelSurfaceIntoOneUniformPositiveNormalSquareR2
open Set Filter Function Topology
open scoped Topology
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "Ω" => (ℝ×ℝ)
def trueNormalFibreMove (g:ℝ)(n:Ω):Ω:=(g*n.1,n.2/g)
def sameStationaryNormalFibre {M C:Type*}(motion:ℝ→M→M)(P:ℝ→C→C)(f:Ω×C→M)(s:ℝ)(y:C)(g:ℝ):Prop:=
  ∀ᶠ n:Ω in 𝓝 0,0<n.1→0<n.2→motion s (f (n,y))=f (trueNormalFibreMove g n,P s y)

theorem one_fixed_original_angular_label_reads_the_entire_positive_fibre_germ_of_any_two_parameter_room
    {C:Type*}[TopologicalSpace C](y:C)(p:Ω×C→Prop)
    (h:∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→p z):
    ∀ᶠ n:Ω in 𝓝 0,0<n.1→0<n.2→p (n,y):=
  (show Tendsto (fun n:Ω=>(n,y)) (𝓝 0) (𝓝 (0,y)) from tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h

theorem the_true_stationary_clock_on_one_physical_normal_fibre_is_unchanged_by_reading_it_in_two_other_native_positive_charts
    {C M:Type*}(motion:ℝ→M→M)(P:ℝ→C→C)(f:Ω×C→M)(s:ℝ)(y:C)(g:ℝ)(gp:0<g)(L R:Ω→M)
    (left:∀ᶠ n:Ω in 𝓝 0,0<n.1→0<n.2→f (n,y)=L n)
    (right:∀ᶠ n:Ω in 𝓝 0,0<n.1→0<n.2→f (n,P s y)=R n)
    (clock:∀ᶠ n:Ω in 𝓝 0,0<n.1→0<n.2→motion s (L n)=R (trueNormalFibreMove g n)):
    sameStationaryNormalFibre motion P f s y g:=by
  have co:Continuous (trueNormalFibreMove g):=(continuous_const.mul continuous_fst).prodMk (continuous_snd.div_const g)
  have zero:trueNormalFibreMove g 0=0:=by change (g*0,(0:ℝ)/g)=((0:ℝ),(0:ℝ));rw [mul_zero,zero_div]
  have tend:Tendsto (trueNormalFibreMove g) (𝓝 0) (𝓝 0):=by simpa only [zero] using (co.tendsto (0:Ω))
  filter_upwards [left,tend.eventually right,clock] with n a b c
  intro u v
  have one:0<(trueNormalFibreMove g n).1:=mul_pos gp u
  have two:0<(trueNormalFibreMove g n).2:=div_pos v gp
  exact (congrArg (motion s) (a u v)).trans ((c u v).trans (b one two).symm)

/-- One clock on a whole marked surface. The central region and the two arms
are invariant under the very same angular flow. Consequently the choice of
one of their true gains along an orbit does not change with time. -/
theorem an_invariant_cover_by_the_original_material_middle_and_two_signed_arms_pays_one_positive_stationary_gain_and_its_cocycle_on_the_same_whole_normal_tube
    {M C:Type*}(motion:ℝ→M→M)(P:ℝ→C→C)(f:Ω×C→M)(U:Fin 3→Set C)
    (all:∀y:C,∃i,y∈U i)(inv:∀i s y,P s y∈U i↔y∈U i)
    (k:Fin 3→ℝ→C→ℝ)(T a:ℝ)
    (localLaw:∀i y,y∈U i→(∀s,0<k i s y) ∧ k i 0 y=1 ∧ k i T y=a ∧
        (∀s t,k i (s+t) y=k i t y*k i s (P t y)) ∧
        ∀s,sameStationaryNormalFibre motion P f s y (k i s y)):
    ∃g:ℝ→C→ℝ,(∀s y,0<g s y) ∧ (∀y,g 0 y=1) ∧ (∀y,g T y=a) ∧
      (∀s t y,g (s+t) y=g t y*g s (P t y)) ∧
      ∀s y,sameStationaryNormalFibre motion P f s y (g s y):=by
  classical
  let sel:C→Fin 3:=fun y=>if y∈U 0 then 0 else if y∈U 1 then 1 else 2
  have picks(y:C):y∈U (sel y):=by
    by_cases h:y∈U 0
    · simpa only [sel,if_pos h] using h
    by_cases j:y∈U 1
    · simpa only [sel,if_neg h,if_pos j] using j
    obtain ⟨i,hi⟩:=all y
    have a':y∈U 2:=by fin_cases i <;> first | exact (h hi).elim | exact (j hi).elim | exact hi
    simpa only [sel,if_neg h,if_neg j] using a'
  have fixed(s:ℝ)(y:C):sel (P s y)=sel y:=by simp only [sel,inv]
  let g:=fun s y=>k (sel y) s y
  have law(y:C):=localLaw (sel y) y (picks y)
  refine ⟨g,fun s y=>(law y).1 s,fun y=>(law y).2.1,fun y=>(law y).2.2.1,?_,fun s y=>(law y).2.2.2.2 s⟩
  intro s t y
  change k (sel y) (s+t) y=k (sel y) t y*k (sel (P t y)) s (P t y)
  rw [fixed]
  exact (law y).2.2.2.1 s t
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_stationary_clock_on_one_physical_normal_fibre_is_unchanged_by_reading_it_in_two_other_native_positive_charts
#print axioms EMClassification.C30RSeatEnds.an_invariant_cover_by_the_original_material_middle_and_two_signed_arms_pays_one_positive_stationary_gain_and_its_cocycle_on_the_same_whole_normal_tube
