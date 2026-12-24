import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_COMMON_LAUNCH_RADIUS_R2
import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem an_all_time_generator_label_action_with_the_true_local_smooth_isometric_germ_on_each_point_of_one_compact_surface_is_jointly_smooth_and_preserves_the_same_angular_metric_at_every_real_time
    {E X:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] [CompactSpace X]
    [IsManifold 𝓘(ℝ,E) ((⊤:ENat):WithTop ENat) X]
    (γ:(x:X)→TangentSpace 𝓘(ℝ,E) x→L[ℝ]TangentSpace 𝓘(ℝ,E) x→L[ℝ]ℝ)
    (P:ℝ→X→X)(z:∀x,P 0 x=x)(law:∀s t x,P (s+t) x=P s (P t x)):
    let I:=𝓘(ℝ,E);let J:=RModel.prod I;let F:=fun b:ℝ×X=>P b.1 b.2
    (∀x:X,∀ᶠ b in 𝓝 ((0:ℝ),x),ContMDiffAt J I ∞ F b ∧ ∀u v:TangentSpace I b.2,
      γ (F b) (mfderiv I I (P b.1) b.2 u) (mfderiv I I (P b.1) b.2 v)=γ b.2 u v)→
    ContMDiff J I ∞ F ∧ ∀s:ℝ,ContMDiff I I ∞ (P s) ∧ ∀x:X,∀u v:TangentSpace I x,
      γ (P s x) (mfderiv I I (P s) x u) (mfderiv I I (P s) x v)=γ x u v:=by
  intro I J F nativeGerm
  let good:=fun f:X→X=>ContMDiff I I ∞ f ∧ ∀x:X,∀u v:TangentSpace I x,γ (f x) (mfderiv I I f x u) (mfderiv I I f x v)=γ x u v
  have idG:good id:=by
    refine ⟨contMDiff_id,?_⟩;intro x u v;rw [mfderiv_id];rfl
  have comp(f g:X→X)(a:good f)(b:good g):good (f ∘ g):=by
    refine ⟨a.1.comp b.1,?_⟩
    intro x u v
    rw [mfderiv_comp x (a.1.contMDiffAt.mdifferentiableAt (by simp)) (b.1.contMDiffAt.mdifferentiableAt (by simp))]
    exact (a.2 (g x) (mfderiv I I g x u) (mfderiv I I g x v)).trans (b.2 x u v)
  let O:Set (ℝ×X):={b|ContMDiffAt J I ∞ F b ∧ ∀u v:TangentSpace I b.2,γ (F b) (mfderiv I I (P b.1) b.2 u) (mfderiv I I (P b.1) b.2 v)=γ b.2 u v}
  have axis(x:X):((0:ℝ),x)∈interior O:=mem_interior_iff_mem_nhds.mpr (nativeGerm x)
  obtain ⟨δ,dp,room⟩:=horizon_generator_compact_frame_common_open_radius (interior O) isOpen_interior axis
  have short(t:ℝ)(near:‖t‖<δ):good (P t):=by
    have hx(x:X):(t,x)∈O:=interior_subset (room t near x)
    refine ⟨?_,fun x=>(hx x).2⟩
    intro x
    have ix:ContMDiffAt I J ∞ (fun y:X=>(t,y)) x:=contMDiffAt_const.prodMk contMDiffAt_id
    exact (hx x).1.comp x ix
  have p0:P 0=id:=funext z
  have mul(s t:ℝ):P (s+t)=P s ∘ P t:=funext (law s t)
  have power(a:ℝ)(g:good (P a))(n:ℕ):good (P ((n:ℝ)*a)):=by
    induction n with
    | zero => rw [Nat.cast_zero,zero_mul,p0];exact idG
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,mul];exact comp _ _ ih g
  have glob(t:ℝ):good (P t):=by
    obtain ⟨n,hn⟩:=exists_nat_gt (‖t‖/δ)
    have pos:0<(n:ℝ):=(div_nonneg (norm_nonneg t) dp.le).trans_lt hn
    have sm:‖t/(n:ℝ)‖<δ:=by
      rw [norm_div,show ‖(n:ℝ)‖=(n:ℝ) from Real.norm_of_nonneg pos.le,div_lt_iff₀ pos]
      simpa only [mul_comm] using (div_lt_iff₀ dp).mp hn
    have eq:(n:ℝ)*(t/(n:ℝ))=t:=by field_simp [pos.ne']
    exact eq ▸ power (t/(n:ℝ)) (short _ sm) n
  refine ⟨?_,glob⟩
  intro b
  let A:=fun v:ℝ×X=>(v.1-b.1,P b.1 v.2)
  have time:ContMDiff J RModel ∞ (fun v:ℝ×X=>v.1-b.1):=contMDiff_fst.sub contMDiff_const
  have space:ContMDiff J I ∞ (fun v:ℝ×X=>P b.1 v.2):=(glob b.1).1.comp contMDiff_snd
  have reg:ContMDiff J J ∞ A:=time.prodMk space
  have step:A b=(0,P b.1 b.2):=by change (b.1-b.1,P b.1 b.2)=(0,P b.1 b.2);rw [sub_self]
  have to0:ContMDiffAt J I ∞ F (A b):=by rw [step];exact (nativeGerm _).self_of_nhds.1
  have eq:F ∘ A=F:=by
    funext v;change P (v.1-b.1) (P b.1 v.2)=P v.1 v.2
    rw [←law,sub_add_cancel]
  exact eq ▸ to0.comp b reg.contMDiffAt
end
end EMClassification
#print axioms EMClassification.an_all_time_generator_label_action_with_the_true_local_smooth_isometric_germ_on_each_point_of_one_compact_surface_is_jointly_smooth_and_preserves_the_same_angular_metric_at_every_real_time
