import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Algebra.LieGroup
open Set Function Filter
open scoped Topology Manifold ContDiff Pointwise
namespace EMClassification.C30RSeatEnds
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RT" => 𝓘(ℝ,ℝ)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C][T2Space C][CompactSpace C]

/-- On one physical compact angle the genuine local ODE launches, not a
hypothetical second angular action, extend uniquely to a smooth action.
Smoothness for large times is proved by taking finitely many small steps. -/
theorem genuine_local_joint_angular_launches_of_one_smooth_vector_on_its_own_compact_label_have_one_unique_complete_jointly_smooth_all_time_action
 (W:(y:C)→TangentSpace PC y)(ws:ContMDiff PC (ModelWithCorners.prod PC PC) 1 (fun y=> (⟨y,W y⟩:TangentBundle PC C)))
 (localLaunch:∀i:C,∃U:Set C,IsOpen U ∧ i∈U ∧ ∃d>0,∃ψ:C×ℝ→C,
   ∀x∈U,ψ (x,0)=x ∧ IsMIntegralCurveOn (fun t=>ψ (x,t)) W (Ioo (-d) d) ∧
   ∀t∈Ioo (-d) d,ContMDiffAt (ModelWithCorners.prod PC RT) PC ∞ ψ (x,t)):
 ∃Φ:C×ℝ→C,ContMDiff (ModelWithCorners.prod PC RT) PC ∞ Φ ∧ (∀x,Φ (x,0)=x) ∧
 (∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W) ∧ ∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t):=by
 classical
 choose U uo mem d dp ψ launch using localLaunch
 obtain ⟨N,cover⟩:=isCompact_univ.elim_finite_subcover U uo (fun x _=>mem_iUnion.mpr ⟨x,mem x⟩)
 have shared(N:Finset C):∃ε>0,∀i∈N,ε≤d i:=by
   induction N using Finset.induction_on with
   | empty=>exact ⟨1,zero_lt_one,by simp⟩
   | @insert i N _ ih=>
     obtain ⟨ε,ep,small⟩:=ih
     refine ⟨min ε (d i),lt_min ep (dp i),?_⟩
     intro k hk
     rcases Finset.mem_insert.mp hk with rfl|h
     · exact min_le_right _ _
     · exact (min_le_left _ _).trans (small _ h)
 obtain ⟨ε,ep,small⟩:=shared N
 have hit(x:C):∃i∈N,x∈U i:=by
   obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (mem_univ x))
   obtain ⟨h,xu⟩ := mem_iUnion.mp hi
   exact ⟨i,h,xu⟩
 have sub(i:C)(hi:i∈N):Ioo (-ε) ε⊆Ioo (-(d i)) (d i):=Ioo_subset_Ioo (neg_le_neg (small _ hi)) (small _ hi)
 have loc(x:C):∃γ:ℝ→C,γ 0=x ∧ IsMIntegralCurveOn γ W (Ioo (-ε) ε):=by
   obtain ⟨i,hi,hx⟩:=hit x;exact ⟨fun t=>ψ i (x,t),(launch i x hx).1,(launch i x hx).2.1.mono (sub i hi)⟩
 choose γ start integral using exists_isMIntegralCurve_of_isMIntegralCurveOn ws ep loc
 let Φ:=fun p:C×ℝ=>γ p.1 p.2
 have group(x:C)(s t:ℝ):γ x (s+t)=γ (γ x s) t:=by
   have eq:=isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀:=0) ws ((integral x).comp_add s) (integral (γ x s)) (by simp [start])
   simpa only [Function.comp_apply,add_comm t s] using congrFun eq t
 have tiny(x:C)(t:ℝ)(ht:t∈Ioo (-ε) ε):ContMDiffAt (ModelWithCorners.prod PC RT) PC ∞ Φ (x,t):=by
   obtain ⟨i,hi,hx⟩:=hit x
   have agree(y:C)(hy:y∈U i):EqOn (γ y) (fun s=>ψ i (y,s)) (Ioo (-(d i)) (d i)) :=
      isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀:=0) ⟨neg_lt_zero.mpr (dp i),dp i⟩ ws ((integral y).isMIntegralCurveOn _) (launch i y hy).2.1 ((start y).trans (launch i y hy).1.symm)
   have xy:(x,t)∈U i×ˢIoo (-(d i)) (d i):=⟨hx,sub i hi ht⟩
   have germ:Φ=ᶠ[𝓝 (x,t)]ψ i:=by filter_upwards [((uo i).prod isOpen_Ioo).mem_nhds xy] with y hy; exact agree y.1 hy.1 hy.2
   exact ((launch i x hx).2.2 t (sub i hi ht)).congr_of_eventuallyEq germ
 have short(s:ℝ)(hs:s∈Ioo (-ε) ε):ContMDiff PC PC ∞ (fun x=>γ x s):=by
   intro x
   exact (tiny x s hs).comp x (contMDiffAt_id.prodMk contMDiffAt_const)
 have all(t:ℝ):ContMDiff PC PC ∞ (fun x=>γ x t):=by
   obtain ⟨n,hn⟩:=exists_nat_gt (|t|/ε)
   have pos:0<(n:ℝ):=lt_of_le_of_lt (div_nonneg (abs_nonneg _) ep.le) hn
   have hsn:t/(n:ℝ)∈Ioo (-ε) ε:=by
     apply abs_lt.mp
     rw [abs_div,abs_of_pos pos]
     exact (div_lt_iff₀ pos).mpr (by linarith only [(div_lt_iff₀ ep).mp hn])
   let s:=t/(n:ℝ)
   have ns:(n:ℝ)*s=t:=by dsimp only [s];field_simp
   have step(m:ℕ):ContMDiff PC PC ∞ (fun x=>γ x ((m:ℝ)*s)):=by
     induction m with
     | zero=>
       have eq:(fun x:C=>γ x (((0:ℕ):ℝ)*s))=id:=by funext x;simpa only [Nat.cast_zero,zero_mul,id_eq] using start x
       rw [eq];exact contMDiff_id
     | succ m ih=>
       have eq:(fun x=>γ x (((m+1:ℕ):ℝ)*s))=(fun x=>γ x s) ∘ (fun x=>γ x ((m:ℝ)*s)):=by
         funext x;rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,group];rfl
       rw [eq];exact (short s hsn).comp ih
   simpa only [ns] using step n
 refine ⟨Φ,?_,start,integral,group⟩
 intro p
 let t₀:=p.2
 let f:=fun q:C×ℝ=>(γ q.1 t₀,q.2-t₀)
 have ff:ContMDiff (ModelWithCorners.prod PC RT) (ModelWithCorners.prod PC RT) ∞ f:=
   ((all t₀).comp contMDiff_fst).prodMk (contMDiff_snd.sub contMDiff_const)
 have z:f p=(γ p.1 t₀,0):=by simp [f,t₀]
 have ss:ContMDiffAt (ModelWithCorners.prod PC RT) PC ∞ Φ (f p):=by rw [z];exact tiny _ 0 ⟨neg_lt_zero.mpr ep,ep⟩
 have same:Φ ∘ f=Φ:=by
   funext q;change γ (γ q.1 t₀) (q.2-t₀)=γ q.1 q.2;rw [←group];congr 1;ring
 exact same ▸ ss.comp p (ff p)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.genuine_local_joint_angular_launches_of_one_smooth_vector_on_its_own_compact_label_have_one_unique_complete_jointly_smooth_all_time_action
