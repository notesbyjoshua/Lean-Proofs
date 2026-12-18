import Nonstarred.Cutoff820.ShortCore820.ArithmeticCertificateSyntax

namespace Erdos272.Nonstarred.Cutoff820.WindowArithmetic

open WindowCertificate

core_total_certificate enclosed820 825 820 3 40
core_total_certificate enclosed826 831 826 3 40
core_total_certificate enclosed832 837 832 3 40
core_total_certificate enclosed838 844 838 3 40
core_total_certificate enclosed845 851 845 3 40
core_total_certificate enclosed852 859 852 3 40
core_total_certificate enclosed860 868 860 3 40
core_total_certificate enclosed869 877 869 3 40
core_total_certificate enclosed878 887 878 3 40
core_total_certificate enclosed888 898 888 3 40
core_total_certificate enclosed899 910 899 3 40
core_total_certificate enclosed911 923 911 3 40
core_total_certificate enclosed924 937 924 3 40
core_total_certificate enclosed938 952 938 3 40
core_total_certificate enclosed953 968 953 3 40
core_total_certificate enclosed969 986 969 3 40
core_total_certificate enclosed987 1007 987 3 40
core_total_certificate enclosed1008 1029 1008 3 40
core_total_certificate enclosed1030 1053 1030 3 40
core_total_certificate enclosed1054 1079 1054 3 40
core_total_certificate enclosed1080 1087 1080 3 40

theorem enclosedCoreGroups_checked : enclosedCoreGroups.all (fun g => Nat.ble (total g.2 3)
    (g.1*(g.1-1)/2+1+g.1^2/40)) = true := by
  simp only [enclosedCoreGroups,List.all_cons,List.all_nil,Bool.and_eq_true_iff]
  and_intros
  · exact enclosed820
  · exact enclosed826
  · exact enclosed832
  · exact enclosed838
  · exact enclosed845
  · exact enclosed852
  · exact enclosed860
  · exact enclosed869
  · exact enclosed878
  · exact enclosed888
  · exact enclosed899
  · exact enclosed911
  · exact enclosed924
  · exact enclosed938
  · exact enclosed953
  · exact enclosed969
  · exact enclosed987
  · exact enclosed1008
  · exact enclosed1030
  · exact enclosed1054
  · exact enclosed1080
  all_goals rfl

#print axioms enclosedCoreGroups_checked

end Erdos272.Nonstarred.Cutoff820.WindowArithmetic
