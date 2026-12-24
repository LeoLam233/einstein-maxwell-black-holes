import C30RSeatEndsTheGaussianQuadraticTimeCoefficientAndTheDriftNormOfOneGenuineDegenerateHorizonDefineOneSmoothCandidateBalanceConstantOnItsOwnEntireOriginalAngularLabel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
open Set Function Filter
open scoped ContDiff Topology Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)

/-- Applying the true inverse function theorem to the constructed integrated
writer retains precisely the original real angular chart and its physical
screen, not a second smooth structure. -/
theorem a_genuine_Euclidean_writer_of_its_own_positive_angular_screen_is_a_centered_smooth_open_chart_with_a_true_smooth_inverse_and_identical_original_metric_readings
 {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]
 {U:Set E}(A:ActualSmoothNHWrittenData U)(i:C)(B:Set Y)(bo:IsOpen B)(center:chartAt Y i i∈B)
 (target:B⊆(chartAt Y i).target)(axis:MapsTo chargedGaussianAngleInjection B U)
 (pos:∀y∈B,0<A.a (chargedGaussianAngleInjection y))
 (X:Y→Y)(xs:ContDiffOn ℝ ∞ X B)(price:∀y∈B,∀u v:Y,let T:=fderiv ℝ X y
 (T u).1*(T v).1+(T u).2*(T v).2=chargedTrueScreenG A (chargedGaussianAngleInjection y) u v):
 let c:=chartAt Y i
 ∃a:OpenPartialHomeomorph C Y,i∈a.source ∧ (∀x∈a.source,x∈c.source ∧ c x∈B) ∧
 ContMDiffOn PC PC ∞ a a.source ∧ ContMDiffOn PC PC ∞ a.symm a.target ∧
 ∀x∈a.source,∀u v:Y,let z:=c x;let J:=fderiv ℝ (a ∘ c.symm) z
 (J u).1*(J v).1+(J u).2*(J v).2=chargedTrueScreenG A (chargedGaussianAngleInjection z) u v:=by
 intro c
 let L:=chargedGaussianAngleInjection
 have inj(y:Y)(hy:y∈B):Injective (fderiv ℝ X y):=by
   change Injective (fderiv ℝ X y).toLinearMap
   apply LinearMap.ker_eq_bot.mp
   rw [LinearMap.ker_eq_bot']
   intro u hu
   have h:=price y hy u u
   change (fderiv ℝ X y u).1*(fderiv ℝ X y u).1+(fderiv ℝ X y u).2*(fderiv ℝ X y u).2=chargedTrueScreenG A (L y) u u at h
   change fderiv ℝ X y u=0 at hu
   rw [hu] at h
   let a:=A.a (L y);let b:=A.b (L y);let c₀:=A.c (L y)
   let d:=a*c₀-b^2
   have pd:0<d:=A.positive _ (axis hy)
   have pa:0<a:=pos _ hy
   have eq:a*u.1*u.1+b*(u.1*u.2+u.2*u.1)+c₀*u.2*u.2=0:=by simpa only [Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,chargedTrueScreenG] using h.symm
   have sq:(a*u.1+b*u.2)^2+d*u.2^2=0:=by dsimp only [d];linear_combination a*eq
   have r₂:u.2=0:=by by_contra nz;linarith only [sq,mul_pos pd (sq_pos_of_ne_zero nz),sq_nonneg (a*u.1+b*u.2)]
   have first:a*u.1=0:=by rw [r₂] at sq;simp only [mul_zero,add_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true] at sq;nlinarith only [sq]
   exact Prod.ext ((mul_eq_zero.mp first).resolve_left pa.ne') r₂
 let equiv(y:Y)(hy:y∈B):Y≃L[ℝ]Y:=(LinearEquiv.ofBijective (fderiv ℝ X y).toLinearMap ⟨inj y hy,LinearMap.injective_iff_surjective.mp (inj y hy)⟩).toContinuousLinearEquiv
 have smooth(y:Y)(hy:y∈B):ContDiffAt ℝ ∞ X y:=xs.contDiffAt (bo.mem_nhds hy)
 have jac(y:Y)(hy:y∈B):HasFDerivAt X (equiv y hy).toContinuousLinearMap y:=(smooth y hy).differentiableAt (by simp) |>.hasFDerivAt
 let p:OpenPartialHomeomorph Y Y:=(smooth (c i) center).toOpenPartialHomeomorph X (jac (c i) center) (by simp)
 let q:=p.restrOpen B bo
 let a:=c.trans q
 have fwd:(q:Y→Y)=X:=rfl
 have at0:c i∈p.source:=(smooth (c i) center).mem_toOpenPartialHomeomorph_source (jac (c i) center) (by simp)
 have all(x:C)(hx:x∈a.source):x∈c.source ∧ c x∈B:=⟨hx.1,hx.2.2⟩
 have eqa:(a:C→Y)=X ∘ c:=rfl
 refine ⟨a,⟨mem_chart_source Y i,at0,center⟩,all,?_,?_,?_⟩
 · intro x hx
   have ch:ContMDiffAt PC PC ∞ c x:=(contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (c.open_source.mem_nhds hx.1)
   have ct:ContMDiffAt PC PC ∞ X (c x):=contMDiffAt_iff_contDiffAt.mpr (smooth _ (all x hx).2)
   rw [eqa];exact (ct.comp x ch).contMDiffWithinAt
 · intro y hy
   have qt:y∈q.target:=hy.1
   have qy:q.symm y∈q.source:=q.map_target qt
   have bg:q.symm y∈B:=qy.2
   have xt:q.symm y∈c.target:=hy.2
   have qi:ContDiffAt ℝ ∞ q.symm y:=q.contDiffAt_symm qt (by rw [fwd];exact jac _ bg) (by rw [fwd];exact smooth _ bg)
   have cs:ContMDiffAt PC PC ∞ c.symm (q.symm y):=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (c.open_target.mem_nhds xt)
   exact (cs.comp y (contMDiffAt_iff_contDiffAt.mpr qi)).contMDiffWithinAt
 · intro x hx u v z J
   have hz:z∈c.target:=c.map_source (all x hx).1
   have germ:(a ∘ c.symm)=ᶠ[𝓝 z]X:=by filter_upwards [c.open_target.mem_nhds hz] with k hk;change X (c (c.symm k))=X k;rw [c.right_inv hk]
   dsimp only [J]
   rw [germ.fderiv_eq];exact price z (all x hx).2 u v
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_genuine_Euclidean_writer_of_its_own_positive_angular_screen_is_a_centered_smooth_open_chart_with_a_true_smooth_inverse_and_identical_original_metric_readings
