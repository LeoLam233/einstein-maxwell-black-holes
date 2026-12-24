import C30RSeatEndsChosenClockGerm
import C30RSeatEndsUnifiedOrdinary
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section

/-- Equality of the two genuine recipient readings along the germ of every
single stationary trajectory is enough to identify them at all times.
The allowable comparison time can vary with the angle. -/
theorem locally_intertwined_physical_label_flows_agree_globally_on_each_actual_stationary_trajectory
    {E X:Type*}[TopologicalSpace E][T2Space E][TopologicalSpace X]
    (F:ℝ→E→E)(P:ℝ→X→X)(j:X→E)(jc:Continuous j)
    (fc:Continuous (fun w:ℝ×E=>F w.1 w.2))(pc:Continuous (fun w:ℝ×X=>P w.1 w.2))
    (fg:∀a b y,F (a+b) y=F a (F b y))(pg:∀a b x,P (a+b) x=P a (P b x))
    (germ:∀x,∀ᶠ a:ℝ in 𝓝 0,F a (j x)=j (P a x)):
    ∀a x,F a (j x)=j (P a x):=by
  intro a x
  let U:Set ℝ:={t|F t (j x)=j (P t x)}
  have closed:IsClosed U:=isClosed_eq (fc.comp (continuous_id.prodMk continuous_const)) (jc.comp (pc.comp (continuous_id.prodMk continuous_const)))
  have start:(0:ℝ)∈U:=(germ x).self_of_nhds
  have opened:IsOpen U:=by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have atzero:Tendsto (fun s:ℝ=>s-t) (𝓝 t) (𝓝 0):=by
      simpa only [sub_self] using (show Continuous (fun s:ℝ=>s-t) by fun_prop).tendsto t
    filter_upwards [atzero.eventually (germ (P t x))] with s reg
    change F s (j x)=j (P s x)
    calc
      F s (j x)=F (s-t) (F t (j x)):= by rw [←fg,sub_add_cancel]
      _=F (s-t) (j (P t x)):=congrArg _ ht
      _=j (P (s-t) (P t x)):=reg
      _=j (P s x):=by rw [←pg,sub_add_cancel]
  have all:U=univ:=(show IsClopen U from ⟨closed,opened⟩).eq_univ ⟨0,start⟩
  exact (show a∈U by rw [all];exact mem_univ a)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.locally_intertwined_physical_label_flows_agree_globally_on_each_actual_stationary_trajectory
