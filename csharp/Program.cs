namespace MiniKernel;

/// <summary>
/// CLI (<c>mini-kernel &lt;file.mk&gt;</c>) plus a dependency-free
/// <c>selftest</c> runner, so the port verifies itself with no test
/// framework packages. <c>SelfTest</c> mirrors the Rust unit tests case for
/// case, then elaborates the shared <c>examples/*.mk</c> files (located by
/// walking up from the build output directory), so the two implementations
/// check each other on identical inputs. Exit codes match the Rust CLI:
/// 0 checked, 1 proof/elaboration failure, 2 usage or I/O error.
/// </summary>
public static class Program
{
    /// Stack size for the checker thread: elaboration and checking recurse
    /// over term depth, so deep-but-legal inputs need far more than a
    /// default thread stack. A front-end change only; the typing rules are
    /// untouched. Inputs deeper than the elaborator caps are still rejected.
    private const int CheckerStackBytes = 256 * 1024 * 1024;

    public static int Main(string[] args)
    {
        if (args.Length == 1 && args[0] == "selftest")
        {
            return SelfTest.Run();
        }
        if (args.Length != 1)
        {
            Console.Error.WriteLine("usage: mini-kernel <file.mk> | selftest");
            return 2;
        }
        string path = args[0];
        int code = 2;
        var thread = new Thread(() => { code = RunFile(path); }, CheckerStackBytes);
        thread.Start();
        thread.Join();
        return code;
    }

    private static int RunFile(string path)
    {
        string src;
        try
        {
            src = File.ReadAllText(path);
        }
        catch (Exception e)
        {
            Console.Error.WriteLine($"cannot read {path}: {e.Message}");
            return 2;
        }
        try
        {
            var (_, log) = Syntax.ElaborateSource(src);
            foreach (string line in log)
            {
                Console.WriteLine(line);
            }
            return 0;
        }
        catch (KernelException e)
        {
            Console.Error.WriteLine($"error: {e.Message}");
            return 1;
        }
    }
}
